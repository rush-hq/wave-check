//! Linear and integer optimisation over exact rationals, and the independent checker of optimality certificates.
//!
//! A certificate is a solution and a proof tree. The solution must satisfy every row, bound and integrality exactly.
//! The tree splits integer variables ("x <= v" and "x >= v + 1" cover every integer), and each leaf carries row
//! multipliers whose weak-duality bound, under that leaf's variable bounds, is no better than the solution's value
//! (nothing better lies there) or proves the leaf empty. A linear program needs a single leaf. The checker trusts no
//! solver: it only adds and multiplies rationals.

use dashu_int::{IBig, UBig};
use dashu_ratio::RBig;

pub type Q = RBig;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Le,
    Ge,
    Eq,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub terms: Vec<(usize, Q)>,
    pub op: Op,
    pub rhs: Q,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Var {
    pub lower: Option<Q>,
    pub upper: Option<Q>,
    pub integer: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearModel {
    pub vars: Vec<Var>,
    pub rows: Vec<Row>,
    pub objective: Vec<(usize, Q)>,
    pub constant: Q,
    pub maximise: bool,
}

/// Variable bounds at one node of a proof tree.
pub type Bounds = Vec<(Option<Q>, Option<Q>)>;

/// Whether some variable's lower bound exceeds its upper bound: the box holds no point at all.
pub fn crosses(bounds: &Bounds) -> bool {
    bounds
        .iter()
        .any(|b| matches!(b, (Some(l), Some(u)) if l > u))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// Integer variable `var` is at most `at` below, at least `at + 1` above.
    Branch {
        var: usize,
        at: IBig,
        below: Box<Node>,
        above: Box<Node>,
    },
    /// Row multipliers whose bound shows no point here beats the solution.
    Bound(Vec<Q>),
    /// Row multipliers whose bound, for the zero objective, is positive: no point lies here.
    Empty(Vec<Q>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    pub solution: Vec<Q>,
    pub tree: Node,
}

#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum CheckError {
    #[error("the solution breaks a row, a bound or an integrality")]
    Infeasible,
    #[error("a leaf's multipliers do not bound the objective at the solution's value")]
    WeakLeaf,
    #[error("a leaf's multipliers do not prove it empty")]
    NotEmpty,
    #[error("a branch splits a continuous or unknown variable")]
    BadBranch,
    #[error("the certificate's sizes do not match the model")]
    Shape,
}

fn gcd(a: &UBig, b: &UBig) -> UBig {
    let (mut a, mut b) = (a.clone(), b.clone());
    while b != UBig::ZERO {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn lcm(a: &UBig, b: &UBig) -> UBig {
    a * b / gcd(a, b)
}

fn dot(terms: &[(usize, Q)], x: &[Q]) -> Q {
    terms.iter().fold(Q::ZERO, |acc, (j, a)| acc + a * &x[*j])
}

fn is_integer(q: &Q) -> bool {
    *q.denominator() == dashu_int::UBig::ONE
}

impl LinearModel {
    /// The variables' bounds, an integer variable's rounded inward: it takes no value between them and the next integer.
    pub fn bounds(&self) -> Bounds {
        self.vars
            .iter()
            .map(|v| match v.integer {
                true => (
                    v.lower.as_ref().map(|l| Q::from(l.ceil())),
                    v.upper.as_ref().map(|u| Q::from(u.floor())),
                ),
                false => (v.lower.clone(), v.upper.clone()),
            })
            .collect()
    }

    pub fn value(&self, x: &[Q]) -> Q {
        dot(&self.objective, x) + &self.constant
    }

    /// Whether `x` satisfies every row, bound and integrality exactly.
    pub fn feasible(&self, x: &[Q]) -> bool {
        x.len() == self.vars.len()
            && self.vars.iter().zip(x).all(|(v, xj)| {
                v.lower.as_ref().is_none_or(|l| xj >= l)
                    && v.upper.as_ref().is_none_or(|u| xj <= u)
                    && (!v.integer || is_integer(xj))
            })
            && self.rows.iter().all(|r| {
                let lhs = dot(&r.terms, x);
                match r.op {
                    Op::Le => lhs <= r.rhs,
                    Op::Ge => lhs >= r.rhs,
                    Op::Eq => lhs == r.rhs,
                }
            })
    }

    /// The weak-duality lower bound on `cost . x` over every x satisfying the rows and `bounds`, from multipliers `y`
    /// (one per row: at least zero on >= rows, at most zero on <= rows, free on = rows); None when a multiplier has the
    /// wrong sign or a reduced cost needs a bound that is infinite. Integrality is ignored, so the bound is valid for
    /// the relaxation and hence for every integer point too.
    pub fn dual_bound(&self, cost: &[(usize, Q)], y: &[Q], bounds: &Bounds) -> Option<Q> {
        if y.len() != self.rows.len() || bounds.len() != self.vars.len() {
            return None;
        }
        let mut reduced = vec![Q::ZERO; self.vars.len()];
        for (j, c) in cost {
            reduced[*j] += c;
        }
        let mut bound = Q::ZERO;
        for (row, yi) in self.rows.iter().zip(y) {
            let sign_ok = match row.op {
                Op::Ge => *yi >= Q::ZERO,
                Op::Le => *yi <= Q::ZERO,
                Op::Eq => true,
            };
            if !sign_ok {
                return None;
            }
            bound += yi * &row.rhs;
            for (j, a) in &row.terms {
                reduced[*j] -= yi * a;
            }
        }
        for (d, (lower, upper)) in reduced.iter().zip(bounds) {
            if *d > Q::ZERO {
                bound += d * lower.as_ref()?;
            } else if *d < Q::ZERO {
                bound += d * upper.as_ref()?;
            }
        }
        Some(bound)
    }

    /// The step between attainable objective values, when every objective term is on an integer variable: the
    /// greatest common divisor of the coefficients. A cost below the incumbent's is then at least one step below.
    pub fn step(&self) -> Option<Q> {
        let all_integer = self
            .objective
            .iter()
            .all(|(j, _)| self.vars.get(*j).is_some_and(|v| v.integer));
        if self.objective.is_empty() || !all_integer {
            return None;
        }
        let denominators = self
            .objective
            .iter()
            .fold(UBig::ONE, |l, (_, c)| lcm(&l, c.denominator()));
        let numerators = self
            .objective
            .iter()
            .map(|(_, c)| c.numerator().clone().into_parts().1 * &denominators / c.denominator())
            .fold(UBig::ZERO, |g, n| gcd(&g, &n));
        (numerators != UBig::ZERO).then(|| Q::from_parts(IBig::from(numerators), denominators))
    }

    /// The objective as a minimisation: maximising `c . x` is minimising `-c . x`.
    pub fn min_cost(&self) -> Vec<(usize, Q)> {
        self.objective
            .iter()
            .map(|(j, c)| (*j, if self.maximise { -c } else { c.clone() }))
            .collect()
    }
}

/// The certified optimal value, or why the certificate does not prove it.
pub fn check(model: &LinearModel, certificate: &Certificate) -> Result<Q, CheckError> {
    if !model.feasible(&certificate.solution) {
        return Err(CheckError::Infeasible);
    }
    let value = model.value(&certificate.solution);
    // As a minimisation of `cost . x`, nothing below `target` may exist.
    let target = if model.maximise {
        -(&value - &model.constant)
    } else {
        &value - &model.constant
    };
    let step = model.step();
    check_node(
        model,
        &model.min_cost(),
        &target,
        step.as_ref(),
        &certificate.tree,
        model.bounds(),
    )?;
    Ok(value)
}

/// Whether `tree` proves that no point satisfies the model: every leaf is empty under its node's bounds.
pub fn check_infeasible(model: &LinearModel, tree: &Node) -> Result<(), CheckError> {
    check_empty(model, tree, model.bounds())
}

fn check_empty(model: &LinearModel, node: &Node, bounds: Bounds) -> Result<(), CheckError> {
    match node {
        Node::Bound(_) => Err(CheckError::WeakLeaf),
        Node::Empty(_) if crosses(&bounds) => Ok(()),
        Node::Empty(y) => match model.dual_bound(&[], y, &bounds) {
            Some(b) if b > Q::ZERO => Ok(()),
            _ => Err(CheckError::NotEmpty),
        },
        Node::Branch {
            var,
            at,
            below,
            above,
        } => {
            let (low, high) = split(model, *var, at, bounds)?;
            check_empty(model, below, low)?;
            check_empty(model, above, high)
        }
    }
}

/// The bounds of a branch's two children: `var <= at` and `var >= at + 1`.
fn split(
    model: &LinearModel,
    var: usize,
    at: &IBig,
    bounds: Bounds,
) -> Result<(Bounds, Bounds), CheckError> {
    if !model.vars.get(var).ok_or(CheckError::Shape)?.integer {
        return Err(CheckError::BadBranch);
    }
    let at = Q::from(at.clone());
    let (mut low, mut high) = (bounds.clone(), bounds);
    low[var].1 = Some(
        low[var]
            .1
            .take()
            .map_or(at.clone(), |u| if u < at { u } else { at.clone() }),
    );
    let next = at + Q::ONE;
    high[var].0 = Some(
        high[var]
            .0
            .take()
            .map_or(next.clone(), |l| if l > next { l } else { next }),
    );
    Ok((low, high))
}

/// A leaf closes when its bound reaches the target, or, when attainable costs lie a `step` apart, comes within less
/// than one step of it: a cheaper point would cost at least a whole step less.
fn closes(bound: &Q, target: &Q, step: Option<&Q>) -> bool {
    bound >= target || step.is_some_and(|s| bound > &(target - s))
}

fn check_node(
    model: &LinearModel,
    cost: &[(usize, Q)],
    target: &Q,
    step: Option<&Q>,
    node: &Node,
    bounds: Bounds,
) -> Result<(), CheckError> {
    match node {
        Node::Bound(y) => match model.dual_bound(cost, y, &bounds) {
            Some(b) if closes(&b, target, step) => Ok(()),
            _ => Err(CheckError::WeakLeaf),
        },
        Node::Empty(_) if crosses(&bounds) => Ok(()),
        Node::Empty(y) => match model.dual_bound(&[], y, &bounds) {
            Some(b) if b > Q::ZERO => Ok(()),
            _ => Err(CheckError::NotEmpty),
        },
        Node::Branch {
            var,
            at,
            below,
            above,
        } => {
            let (low, high) = split(model, *var, at, bounds)?;
            check_node(model, cost, target, step, below, low)?;
            check_node(model, cost, target, step, above, high)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: u64) -> Q {
        Q::from_parts(IBig::from(n), dashu_int::UBig::from(d))
    }

    /// maximise 3x + 2y s.t. x + y <= 4, x + 3y <= 6, x <= 3, x, y >= 0: optimum 11 at (3, 1) continuous.
    fn lp(integer: bool) -> LinearModel {
        let var = |upper| Var {
            lower: Some(Q::ZERO),
            upper,
            integer,
        };
        LinearModel {
            vars: vec![var(Some(q(3, 1))), var(None)],
            rows: vec![
                Row {
                    terms: vec![(0, q(1, 1)), (1, q(1, 1))],
                    op: Op::Le,
                    rhs: q(4, 1),
                },
                Row {
                    terms: vec![(0, q(1, 1)), (1, q(3, 1))],
                    op: Op::Le,
                    rhs: q(6, 1),
                },
            ],
            objective: vec![(0, q(3, 1)), (1, q(2, 1))],
            constant: Q::ZERO,
            maximise: true,
        }
    }

    #[test]
    fn a_duality_certificate_proves_the_lp_optimum_and_a_weaker_one_is_rejected() {
        let model = lp(false);
        // Minimising -3x - 2y: multiplier -2 on the first row gives reduced costs (-1, 0); x <= 3 bounds the rest.
        let good = Certificate {
            solution: vec![q(3, 1), q(1, 1)],
            tree: Node::Bound(vec![q(-2, 1), Q::ZERO]),
        };
        assert_eq!(check(&model, &good), Ok(q(11, 1)));
        let suboptimal = Certificate {
            solution: vec![q(2, 1), q(1, 1)],
            ..good.clone()
        };
        assert_eq!(check(&model, &suboptimal), Err(CheckError::WeakLeaf));
        let wrong_sign = Certificate {
            tree: Node::Bound(vec![q(2, 1), Q::ZERO]),
            ..good.clone()
        };
        assert_eq!(check(&model, &wrong_sign), Err(CheckError::WeakLeaf));
        let outside = Certificate {
            solution: vec![q(3, 1), q(2, 1)],
            ..good
        };
        assert_eq!(check(&model, &outside), Err(CheckError::Infeasible));
    }

    #[test]
    fn a_branch_tree_proves_an_integer_optimum_and_rejects_bad_trees() {
        // maximise x + y s.t. 2x + 2y <= 3, x, y >= 0 integer: the relaxation reaches 3/2, the integer optimum is 1.
        let model = LinearModel {
            vars: vec![
                Var {
                    lower: Some(Q::ZERO),
                    upper: None,
                    integer: true
                };
                2
            ],
            rows: vec![Row {
                terms: vec![(0, q(2, 1)), (1, q(2, 1))],
                op: Op::Le,
                rhs: q(3, 1),
            }],
            objective: vec![(0, q(1, 1)), (1, q(1, 1))],
            constant: Q::ZERO,
            maximise: true,
        };
        let bound = |y: i64| Box::new(Node::Bound(vec![q(y, 1)]));
        let empty = || Box::new(Node::Empty(vec![q(-1, 1)]));
        let split = |var, at: i64, below, above| {
            Box::new(Node::Branch {
                var,
                at: IBig::from(at),
                below,
                above,
            })
        };
        // x = 0: y <= 1 gives x + y <= 1, y >= 2 breaks the row; x = 1 likewise with y <= 0; x >= 2 breaks the row.
        let tree = *split(
            0,
            0,
            split(1, 1, bound(0), empty()),
            split(0, 1, split(1, 0, bound(0), empty()), empty()),
        );
        let certificate = Certificate {
            solution: vec![q(1, 1), Q::ZERO],
            tree: tree.clone(),
        };
        assert_eq!(check(&model, &certificate), Ok(q(1, 1)));
        // With integer costs a step of 1 apart, the relaxation alone proves 1: it bounds the value by 3/2, and no
        // integer point reaches 2. A worse claimed solution (0) is still rejected, as 3/2 is not below 1.
        let single = |value: i64| Certificate {
            solution: vec![q(value, 1), Q::ZERO],
            tree: Node::Bound(vec![q(-1, 2)]),
        };
        assert_eq!(model.step(), Some(q(1, 1)));
        assert_eq!(check(&model, &single(1)), Ok(q(1, 1)));
        assert_eq!(check(&model, &single(0)), Err(CheckError::WeakLeaf));
        // Costs 1/2 apart (objective x/2 + y/2): the step shrinks with them, and 3/4 against 1/2 is too weak.
        let halves = LinearModel {
            objective: vec![(0, q(1, 2)), (1, q(1, 2))],
            ..model.clone()
        };
        assert_eq!(halves.step(), Some(q(1, 2)));
        assert_eq!(check(&halves, &single(1)), Err(CheckError::WeakLeaf));
        // An "empty" leaf that is not empty is rejected.
        let false_empty = Certificate {
            solution: vec![q(1, 1), Q::ZERO],
            tree: *split(0, 0, split(1, 1, bound(0), empty()), empty()),
        };
        assert_eq!(check(&model, &false_empty), Err(CheckError::NotEmpty));
        let continuous = LinearModel {
            vars: vec![
                Var {
                    lower: Some(Q::ZERO),
                    upper: None,
                    integer: false
                };
                2
            ],
            ..model
        };
        let relaxed = Certificate {
            solution: vec![q(3, 2), Q::ZERO],
            tree,
        };
        assert_eq!(check(&continuous, &relaxed), Err(CheckError::BadBranch));
    }

    #[test]
    fn an_emptiness_proof_for_a_model_with_points_is_rejected() {
        let model = lp(false);
        assert_eq!(
            check_infeasible(&model, &Node::Empty(vec![Q::ZERO, Q::ZERO])),
            Err(CheckError::NotEmpty)
        );
        assert_eq!(
            check_infeasible(&model, &Node::Empty(vec![q(-1, 1), Q::ZERO])),
            Err(CheckError::NotEmpty)
        );
        assert_eq!(
            check_infeasible(&model, &Node::Bound(vec![Q::ZERO, Q::ZERO])),
            Err(CheckError::WeakLeaf)
        );
    }
}
