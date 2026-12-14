//! The certificates Wave returns with a verdict, as JSON, and their check. A bundle is self-contained: the model or
//! clauses and the proof, so anyone can re-verify it with this crate alone. Rationals are written "n" or "n/d".
//!
//! ```json
//! {"kind": "linear-optimum", "model": {...}, "certificate": {"solution": ["7/8", ...], "tree": {"bound": [...]}}}
//! {"kind": "linear-infeasible", "model": {...}, "tree": {"empty": [...]}}
//! {"kind": "refutation", "clauses": [[1, -2], ...], "proof": "<LIDRUP text>", "atoms": {"1": "adult(bob)"}, "shows": "..."}
//! ```
//! A refutation's `atoms` name what its literals stand for and `shows` says what Wave grounded the clauses from; both
//! are for a reader auditing that grounding and are not checked here.

use dashu_int::{IBig, UBig};
use serde_json::{Value, json};

use crate::linear::{Certificate, LinearModel, Node, Op, Q, Row, Var, check, check_infeasible};

#[derive(Debug, thiserror::Error)]
pub enum BundleError {
    #[error("the bundle is malformed: {0}")]
    Shape(String),
    #[error("the certificate does not prove the claim: {0}")]
    Rejected(String),
}

fn shape(what: impl Into<String>) -> BundleError {
    BundleError::Shape(what.into())
}

pub fn encode_q(q: &Q) -> Value {
    json!(q.to_string())
}

pub fn decode_q(v: &Value) -> Result<Q, BundleError> {
    let text = v.as_str().ok_or_else(|| shape("a rational is a string"))?;
    let (n, d) = text.split_once('/').unwrap_or((text, "1"));
    let n: IBig = n
        .trim()
        .parse()
        .map_err(|_| shape(format!("not a rational: {text:?}")))?;
    let d: UBig = d
        .trim()
        .parse()
        .map_err(|_| shape(format!("not a rational: {text:?}")))?;
    if d == UBig::ZERO {
        return Err(shape(format!("a zero denominator: {text:?}")));
    }
    Ok(Q::from_parts(n, d))
}

fn decode_qs(v: &Value) -> Result<Vec<Q>, BundleError> {
    v.as_array()
        .ok_or_else(|| shape("a list of rationals"))?
        .iter()
        .map(decode_q)
        .collect()
}

fn encode_terms(terms: &[(usize, Q)]) -> Value {
    Value::Array(
        terms
            .iter()
            .map(|(j, a)| json!([j, a.to_string()]))
            .collect(),
    )
}

fn decode_terms(v: &Value) -> Result<Vec<(usize, Q)>, BundleError> {
    v.as_array()
        .ok_or_else(|| shape("terms are [[column, coefficient], ...]"))?
        .iter()
        .map(|t| match t.as_array().map(Vec::as_slice) {
            Some([j, a]) => Ok((
                j.as_u64().ok_or_else(|| shape("a column is an index"))? as usize,
                decode_q(a)?,
            )),
            _ => Err(shape("a term is [column, coefficient]")),
        })
        .collect()
}

fn optional_q(v: Option<&Value>) -> Result<Option<Q>, BundleError> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(x) => decode_q(x).map(Some),
    }
}

pub fn encode_model(m: &LinearModel) -> Value {
    let op = |o: Op| match o {
        Op::Le => "<=",
        Op::Ge => ">=",
        Op::Eq => "=",
    };
    json!({
        "vars": m.vars.iter().map(|v| json!({"lower": v.lower.as_ref().map(encode_q), "upper": v.upper.as_ref().map(encode_q), "integer": v.integer})).collect::<Vec<_>>(),
        "rows": m.rows.iter().map(|r| json!({"terms": encode_terms(&r.terms), "op": op(r.op), "rhs": encode_q(&r.rhs)})).collect::<Vec<_>>(),
        "objective": encode_terms(&m.objective),
        "constant": encode_q(&m.constant),
        "maximise": m.maximise,
    })
}

pub fn decode_model(v: &Value) -> Result<LinearModel, BundleError> {
    let list = |k: &str| {
        v.get(k)
            .and_then(Value::as_array)
            .ok_or_else(|| shape(format!("a model needs {k}")))
    };
    let vars = list("vars")?
        .iter()
        .map(|x| {
            Ok(Var {
                lower: optional_q(x.get("lower"))?,
                upper: optional_q(x.get("upper"))?,
                integer: x.get("integer").and_then(Value::as_bool).unwrap_or(false),
            })
        })
        .collect::<Result<Vec<_>, BundleError>>()?;
    let rows = list("rows")?
        .iter()
        .map(|r| {
            let op = match r.get("op").and_then(Value::as_str) {
                Some("<=") => Op::Le,
                Some(">=") => Op::Ge,
                Some("=") => Op::Eq,
                other => return Err(shape(format!("an unknown row operator {other:?}"))),
            };
            Ok(Row {
                terms: decode_terms(r.get("terms").unwrap_or(&Value::Null))?,
                op,
                rhs: decode_q(r.get("rhs").unwrap_or(&Value::Null))?,
            })
        })
        .collect::<Result<Vec<_>, BundleError>>()?;
    let model = LinearModel {
        vars,
        rows,
        objective: decode_terms(v.get("objective").unwrap_or(&Value::Null))?,
        constant: decode_q(v.get("constant").unwrap_or(&json!("0")))?,
        maximise: v.get("maximise").and_then(Value::as_bool).unwrap_or(false),
    };
    let width = model.vars.len();
    let in_range = |terms: &[(usize, Q)]| terms.iter().all(|(j, _)| *j < width);
    if !in_range(&model.objective) || !model.rows.iter().all(|r| in_range(&r.terms)) {
        return Err(shape("a term names a column the model does not have"));
    }
    Ok(model)
}

pub fn encode_node(n: &Node) -> Value {
    let qs = |ys: &[Q]| Value::Array(ys.iter().map(encode_q).collect());
    match n {
        Node::Bound(y) => json!({"bound": qs(y)}),
        Node::Empty(y) => json!({"empty": qs(y)}),
        Node::Branch {
            var,
            at,
            below,
            above,
        } => {
            json!({"branch": {"var": var, "at": at.to_string(), "below": encode_node(below), "above": encode_node(above)}})
        }
    }
}

pub fn decode_node(v: &Value) -> Result<Node, BundleError> {
    if let Some(y) = v.get("bound") {
        return Ok(Node::Bound(decode_qs(y)?));
    }
    if let Some(y) = v.get("empty") {
        return Ok(Node::Empty(decode_qs(y)?));
    }
    let b = v
        .get("branch")
        .ok_or_else(|| shape("a node is bound, empty or branch"))?;
    Ok(Node::Branch {
        var: b
            .get("var")
            .and_then(Value::as_u64)
            .ok_or_else(|| shape("a branch needs var"))? as usize,
        at: b
            .get("at")
            .and_then(Value::as_str)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| shape("a branch needs at"))?,
        below: Box::new(decode_node(
            b.get("below")
                .ok_or_else(|| shape("a branch needs below"))?,
        )?),
        above: Box::new(decode_node(
            b.get("above")
                .ok_or_else(|| shape("a branch needs above"))?,
        )?),
    })
}

pub fn optimum_bundle(model: &LinearModel, certificate: &Certificate) -> Value {
    json!({"kind": "linear-optimum", "model": encode_model(model),
           "certificate": {"solution": certificate.solution.iter().map(encode_q).collect::<Vec<_>>(), "tree": encode_node(&certificate.tree)}})
}

pub fn infeasible_bundle(model: &LinearModel, tree: &Node) -> Value {
    json!({"kind": "linear-infeasible", "model": encode_model(model), "tree": encode_node(tree)})
}

/// What a bundle proves, once checked: the optimal value, that no point exists, or that the clauses are unsatisfiable.
pub fn check_bundle(bundle: &Value) -> Result<String, BundleError> {
    let reject = |e: &dyn std::fmt::Display| BundleError::Rejected(e.to_string());
    match bundle.get("kind").and_then(Value::as_str) {
        Some("linear-optimum") => {
            let model = decode_model(bundle.get("model").ok_or_else(|| shape("no model"))?)?;
            let c = bundle
                .get("certificate")
                .ok_or_else(|| shape("no certificate"))?;
            let certificate = Certificate {
                solution: decode_qs(c.get("solution").ok_or_else(|| shape("no solution"))?)?,
                tree: decode_node(c.get("tree").ok_or_else(|| shape("no tree"))?)?,
            };
            if certificate.solution.len() != model.vars.len() {
                return Err(shape("the solution's length differs from the model's"));
            }
            let value = check(&model, &certificate).map_err(|e| reject(&e))?;
            Ok(format!(
                "optimal value {value} ({})",
                if model.maximise { "maximum" } else { "minimum" }
            ))
        }
        Some("linear-infeasible") => {
            let model = decode_model(bundle.get("model").ok_or_else(|| shape("no model"))?)?;
            check_infeasible(
                &model,
                &decode_node(bundle.get("tree").ok_or_else(|| shape("no tree"))?)?,
            )
            .map_err(|e| reject(&e))?;
            Ok("no point satisfies the model".into())
        }
        Some("refutation") => {
            let clauses: Vec<Vec<i32>> = bundle
                .get("clauses")
                .and_then(Value::as_array)
                .ok_or_else(|| shape("no clauses"))?
                .iter()
                .map(|c| {
                    c.as_array()
                        .ok_or_else(|| shape("a clause is a list of literals"))?
                        .iter()
                        .map(literal)
                        .collect::<Result<Vec<i32>, _>>()
                })
                .collect::<Result<_, _>>()?;
            let proof = bundle
                .get("proof")
                .and_then(Value::as_str)
                .ok_or_else(|| shape("no proof"))?;
            crate::refutation::check(&clauses, proof).map_err(|e| reject(&e))?;
            Ok(match bundle.get("shows").and_then(Value::as_str) {
                Some(shows) => {
                    format!("the clauses are unsatisfiable (Wave's grounding of: {shows})")
                }
                None => "the clauses are unsatisfiable".into(),
            })
        }
        other => Err(shape(format!("an unknown kind {other:?}"))),
    }
}

/// A clause literal: a nonzero whole number that fits in 32 bits; dropping any other would strengthen the clause.
fn literal(l: &Value) -> Result<i32, BundleError> {
    l.as_i64()
        .and_then(|l| i32::try_from(l).ok())
        .filter(|l| *l != 0)
        .ok_or_else(|| shape(format!("{l} is not a literal")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: u64) -> Q {
        Q::from_parts(IBig::from(n), UBig::from(d))
    }

    /// maximise x + y s.t. 3x + y <= 4, x + 3y <= 5, x, y >= 0: optimum 9/4 at (7/8, 11/8), duals (1/4, 1/4).
    fn lp() -> (LinearModel, Certificate) {
        let var = Var {
            lower: Some(Q::ZERO),
            upper: None,
            integer: false,
        };
        let model = LinearModel {
            vars: vec![var.clone(), var],
            rows: vec![
                Row {
                    terms: vec![(0, q(3, 1)), (1, q(1, 1))],
                    op: Op::Le,
                    rhs: q(4, 1),
                },
                Row {
                    terms: vec![(0, q(1, 1)), (1, q(3, 1))],
                    op: Op::Le,
                    rhs: q(5, 1),
                },
            ],
            objective: vec![(0, q(1, 1)), (1, q(1, 1))],
            constant: Q::ZERO,
            maximise: true,
        };
        (
            model,
            Certificate {
                solution: vec![q(7, 8), q(11, 8)],
                tree: Node::Bound(vec![q(-1, 4), q(-1, 4)]),
            },
        )
    }

    #[test]
    fn test_an_optimum_bundle_round_trips_and_checks() {
        let (model, certificate) = lp();
        let bundle = optimum_bundle(&model, &certificate);
        assert_eq!(decode_model(&bundle["model"]).expect("a model"), model);
        assert_eq!(
            check_bundle(&bundle).expect("it checks"),
            "optimal value 9/4 (maximum)"
        );
    }

    #[test]
    fn test_a_tampered_bundle_is_rejected() {
        let (model, certificate) = lp();
        let mut better = optimum_bundle(&model, &certificate);
        better["model"]["rows"][0]["rhs"] = json!("5");
        assert!(matches!(
            check_bundle(&better),
            Err(BundleError::Rejected(_))
        ));
        let mut wrong_solution = optimum_bundle(&model, &certificate);
        wrong_solution["certificate"]["solution"] = json!(["1", "1"]);
        assert!(check_bundle(&wrong_solution).is_err());
    }

    #[test]
    fn test_a_refutation_bundle_checks_and_a_wrong_proof_does_not() {
        // (a or b), (not a or b), (a or not b), (not a or not b): no model.
        let clauses = json!([[1, 2], [-1, 2], [1, -2], [-1, -2]]);
        let inputs = "i 1 1 2 0\ni 2 -1 2 0\ni 3 1 -2 0\ni 4 -1 -2 0\nq 0\n";
        let valid = json!({"kind": "refutation", "clauses": clauses, "proof": format!("{inputs}l 5 2 0 1 2 0\ns UNSATISFIABLE\nu 0 5 3 4 0\n")});
        assert_eq!(
            check_bundle(&valid).expect("it checks"),
            "the clauses are unsatisfiable"
        );
        let wrong_hint = json!({"kind": "refutation", "clauses": clauses, "proof": format!("{inputs}l 5 2 0 1 3 0\ns UNSATISFIABLE\nu 0 5 3 4 0\n")});
        assert!(matches!(
            check_bundle(&wrong_hint),
            Err(BundleError::Rejected(_))
        ));
    }

    #[test]
    fn test_a_literal_that_is_not_a_nonzero_whole_number_is_refused_not_dropped() {
        // Dropping 2.0 from (1 or 2.0) would leave (1), and with (not 1) a satisfiable set would pass as refuted.
        let proof = "i 1 1 0\ni 2 -1 0\nq 0\ns UNSATISFIABLE\nu 0 1 2 0\n";
        for clause in [
            json!([1, 2.0]),
            json!([1, "2"]),
            json!([1, 0]),
            json!([1, 4_294_967_296_i64]),
        ] {
            let b = json!({"kind": "refutation", "clauses": [clause, [-1]], "proof": proof});
            assert!(
                matches!(check_bundle(&b), Err(BundleError::Shape(_))),
                "{b}"
            );
        }
    }
}
