//! An independent checker for CaDiCaL's LIDRUP refutations. Every input clause the proof declares must be one of
//! ours; every lemma and the final empty clause must follow by unit propagation over the clauses its hints name.
//! Shares nothing with the solver beyond the clause list.

use std::collections::{BTreeSet, HashMap};

#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum ProofError {
    #[error("line {0}: malformed proof line")]
    Malformed(usize),
    #[error("line {0}: the proof declares an input clause that is not in the formula")]
    ForeignInput(usize),
    #[error("line {0}: a hint names an unknown or deleted clause")]
    UnknownHint(usize),
    #[error("line {0}: the hints do not derive the clause by unit propagation")]
    NotImplied(usize),
    #[error("line {0}: the refutation rests on assumptions")]
    Assumptions(usize),
    #[error("the proof never derives the empty clause")]
    Incomplete,
}

/// Accepts when `proof` (LIDRUP text) refutes `cnf` (clauses as non-zero signed variable numbers).
pub fn check(cnf: &[Vec<i32>], proof: &str) -> Result<(), ProofError> {
    if cnf.iter().any(Vec::is_empty) {
        return Ok(());
    }
    let ours: BTreeSet<Vec<i32>> = cnf.iter().map(|c| normal(c)).collect();
    let mut clauses: HashMap<i64, Vec<i32>> = HashMap::new();
    for (n, line) in proof.lines().enumerate() {
        let number = n + 1;
        let tokens: Vec<&str> = line.split_whitespace().collect();
        match tokens.first().copied() {
            Some("i") => {
                let (id, clause) = identified(&tokens[1..], number)?;
                if !ours.contains(&normal(&clause)) {
                    return Err(ProofError::ForeignInput(number));
                }
                clauses.insert(id, clause);
            }
            Some("l") => {
                let (id, rest) = tokens[1..]
                    .split_first()
                    .ok_or(ProofError::Malformed(number))?;
                let id: i64 = id.parse().map_err(|_| ProofError::Malformed(number))?;
                let (clause, hints) = clause_and_hints(rest, number)?;
                derived(&clauses, &clause, &hints, number)?;
                clauses.insert(id, clause);
            }
            Some("d") => {
                for id in numbers(&tokens[1..], number)?
                    .into_iter()
                    .filter(|&x| x != 0)
                {
                    clauses.remove(&id);
                }
            }
            Some("q") if numbers(&tokens[1..], number)? != [0] => {
                return Err(ProofError::Assumptions(number));
            }
            Some("u") => {
                let (clause, hints) = clause_and_hints(&tokens[1..], number)?;
                if !clause.is_empty() {
                    return Err(ProofError::Assumptions(number));
                }
                return derived(&clauses, &clause, &hints, number);
            }
            _ => {}
        }
    }
    Err(ProofError::Incomplete)
}

fn normal(clause: &[i32]) -> Vec<i32> {
    let mut c = clause.to_vec();
    c.sort_unstable();
    c.dedup();
    c
}

fn numbers(tokens: &[&str], line: usize) -> Result<Vec<i64>, ProofError> {
    tokens
        .iter()
        .map(|t| t.parse().map_err(|_| ProofError::Malformed(line)))
        .collect()
}

fn literals(xs: &[i64], line: usize) -> Result<Vec<i32>, ProofError> {
    xs.iter()
        .map(|&x| i32::try_from(x).map_err(|_| ProofError::Malformed(line)))
        .collect()
}

/// `id lits 0`.
fn identified(tokens: &[&str], line: usize) -> Result<(i64, Vec<i32>), ProofError> {
    let xs = numbers(tokens, line)?;
    match xs.split_first() {
        Some((&id, rest)) if rest.last() == Some(&0) => {
            Ok((id, literals(&rest[..rest.len() - 1], line)?))
        }
        _ => Err(ProofError::Malformed(line)),
    }
}

/// `lits 0 hints 0`.
fn clause_and_hints(tokens: &[&str], line: usize) -> Result<(Vec<i32>, Vec<i64>), ProofError> {
    let xs = numbers(tokens, line)?;
    let zero = xs
        .iter()
        .position(|&x| x == 0)
        .ok_or(ProofError::Malformed(line))?;
    let rest = &xs[zero + 1..];
    if rest.last() != Some(&0) {
        return Err(ProofError::Malformed(line));
    }
    Ok((
        literals(&xs[..zero], line)?,
        rest[..rest.len() - 1].to_vec(),
    ))
}

/// Falsify the clause, then each hint must become unit (extending the assignment) until one is falsified.
fn derived(
    clauses: &HashMap<i64, Vec<i32>>,
    clause: &[i32],
    hints: &[i64],
    line: usize,
) -> Result<(), ProofError> {
    let mut value: HashMap<i32, bool> = clause.iter().map(|&l| (l.abs(), l < 0)).collect();
    for h in hints {
        let hinted = clauses.get(h).ok_or(ProofError::UnknownHint(line))?;
        match unit(&value, hinted, line)? {
            None => return Ok(()),
            Some(l) => {
                value.insert(l.abs(), l > 0);
            }
        }
    }
    Err(ProofError::NotImplied(line))
}

/// The one unassigned literal of a clause whose others are all false, or None if every literal is false.
fn unit(
    value: &HashMap<i32, bool>,
    clause: &[i32],
    line: usize,
) -> Result<Option<i32>, ProofError> {
    let mut open = None;
    for &l in clause {
        match value.get(&l.abs()).map(|&v| v == (l > 0)) {
            Some(true) => return Err(ProofError::NotImplied(line)),
            Some(false) => {}
            None if open.is_none() || open == Some(l) => open = Some(l),
            None => return Err(ProofError::NotImplied(line)),
        }
    }
    Ok(open)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// (a ∨ b), (¬a ∨ b), (a ∨ ¬b), (¬a ∨ ¬b): no model.
    fn cnf() -> Vec<Vec<i32>> {
        vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]]
    }

    const INPUTS: &str = "i 1 1 2 0\ni 2 -1 2 0\ni 3 1 -2 0\ni 4 -1 -2 0\nq 0\n";

    #[test]
    fn a_valid_refutation_is_accepted() {
        assert_eq!(
            check(
                &cnf(),
                &format!("{INPUTS}l 5 2 0 1 2 0\ns UNSATISFIABLE\nu 0 5 3 4 0\n")
            ),
            Ok(())
        );
    }

    #[test]
    fn wrong_hints_foreign_inputs_assumptions_and_missing_conclusions_are_rejected() {
        assert_eq!(
            check(&cnf(), &format!("{INPUTS}l 5 2 0 1 3 0\n")),
            Err(ProofError::NotImplied(6))
        );
        assert_eq!(
            check(&cnf(), &format!("{INPUTS}l 5 2 0 1 2 0\n")),
            Err(ProofError::Incomplete)
        );
        assert_eq!(
            check(&cnf(), "i 1 1 0\ni 2 -1 0\nu 0 1 2 0\n"),
            Err(ProofError::ForeignInput(1))
        );
        assert_eq!(
            check(
                &cnf(),
                &format!("{INPUTS}l 5 2 0 1 2 0\nd 5 0\nu 0 5 3 4 0\n")
            ),
            Err(ProofError::UnknownHint(8))
        );
        assert_eq!(
            check(&cnf(), "i 1 1 2 0\nq 1 0\n"),
            Err(ProofError::Assumptions(2))
        );
    }
}
