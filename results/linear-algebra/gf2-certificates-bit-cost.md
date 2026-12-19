# R-LA-07 · Kernel structure, contradiction certificates and bit cost

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Cert.lean` (namespace `Archive.LinearAlgebra`)

## Proposition

1. **Kernel structure:** the solution set of a system is a coset of the solution
   set of its homogeneous part (`solves_coset`).
2. **Contradiction certificate:** the elimination run to the end (`reduceAll`)
   either reaches a solved system or an explicit contradiction `0 = 1`. A tagged
   run keeps, for every reached equation, the input equations that sum to it; the
   final contradiction row therefore carries an explicit combination
   `0 = 1`, a `Certificate`. A certificate refutes every solution: if `x` solved
   the system, the same combination would evaluate to both `0` and `1`.
3. **Bit cost:** the structural search is counted in *bit* operations and bounded
   by `(S.length + 1) * (n + 1) * (n + 1)`, i.e. `O(m n²)`
   (`bitOpsSolve_le`). The faithful charge `bitOpsStepFaithful n m = m * (n + 2)`
   (one head test plus one `n + 1`-bit XOR pass per row) also satisfies the same
   bound (`bitOpsSolveFaithful_le`).

## Definitions and hypotheses

`Certificate S n` bundles the input equations used, their coefficient-row sum,
their right-hand-side sum, and the proofs that the sums are as stated and that
the coefficient sum is the zero row of length `n` while the right-hand side is
one.

## Proof status

Complete for the statements above.

## Lean evidence

`solves_coset`, `reduceAll`, the tagged-run invariant, `bitOpsSolve_le`,
`bitOpsStepFaithful_eq`, `bitOpsSolveFaithful_le`.

## Limits

The cost is an arithmetic model: it counts the described bit operations of one
column pass, not allocation, pointer or pattern-match work. No operational
semantics is defined in this module - that is R-LA-08.
