# wave-check

The independent checker for the proofs Wave returns with a certified verdict. You can re-check a stamp yourself, without trusting Wave's solvers or servers.

It is small enough to read in an afternoon: about 1,100 lines of Rust and four dependencies (exact integers and fractions, JSON, error types). It solves nothing. It only checks, using exact fraction arithmetic and unit propagation.

## Install

```sh
cargo install --locked --git https://github.com/orbitaldrift/wave-check
```

## Use

```sh
wave-check proof.json      # or: wave-check < proof.json
```

Every bundle in the file must check. The exit code tells you the result:
- **0:** every bundle is valid.
- **1:** a bundle is invalid. The output names the bundle and the reason.
- **2:** the file could not be read, or is not JSON.

## Try it

```sh
$ wave-check examples/workshop-optimum.json
bundle 1: valid: optimal value 18 (maximum)

$ wave-check examples/seating-logic.json
bundle 1: valid: the clauses are unsatisfiable (Wave's grounding of: reading 1, with the claim negated, has no model)
bundle 2: valid: the clauses are unsatisfiable (Wave's grounding of: reading 2, with the claim negated, has no model)

$ wave-check examples/tampered-optimum.json
bundle 1: INVALID: the certificate does not prove the claim: the solution breaks a row, a bound or an integrality
```

- **`workshop-optimum.json`** is Wave's proof that 18 is the best profit for this text: "A chair earns 3 and a table earns 5. There are 4 hours of saw time: a chair takes 1 hour and a table takes 1 hour. At most 3 tables can be sold."
- **`seating-logic.json`** proves "Ana sits in the front" from: "Ana, Ben and Cai each sit in exactly one of two rows, front or back. Ana and Ben sit in different rows. Ben sits in the back." It holds one refutation for each independent reading of the text.
- **`tampered-optimum.json`** is the workshop proof with its solution changed, which the checker rejects.

## What it checks

A file is `{"bundles": [...]}`, or a single bundle. Each bundle is self-contained. Fractions are written as strings, `"n"` or `"n/d"`.

**`linear-optimum`:** the optimum of a linear or integer program. The fields are `model` (variables with bounds and integrality, rows, objective) and `certificate` (a solution and a proof tree).
- The solution must satisfy every row, bound and integrality exactly.
- The tree splits integer variables (`x <= v` or `x >= v + 1`).
- Each leaf carries row multipliers. Their weak-duality bound shows that nothing better than the solution lies in that leaf, or that the leaf is empty.
- A linear program needs a single leaf.

**`linear-infeasible`:** a `model` and a `tree` whose every leaf is proved empty.

**`refutation`:** `clauses` (CNF, as signed variable numbers) and a `proof` in LIDRUP, CaDiCaL's proof format with hints.
- Every input clause the proof declares must be among the given clauses.
- Every lemma, and the final empty clause, must follow by unit propagation from the clauses its hints name.
- A logic claim is certified when its negation, together with the source's facts and rules, has no model.
- `atoms` says what each variable stands for, and `shows` what Wave grounded the clauses from. Both are there for a reader auditing the grounding; they are not checked.

## What a valid result means, and what it does not

A valid bundle proves the stated result about the model or clauses in the file. It does not show that the model is a faithful reading of the original text. Wave checks that separately, by requiring independent readings of the text to agree, and the file carries one bundle per reading. Read `atoms`, or the model, to see what was proved.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
