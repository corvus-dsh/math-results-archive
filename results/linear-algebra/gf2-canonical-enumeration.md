# R-LA-06 · The solution enumeration is canonical and duplicate-free

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Nodup.lean` (namespace `Archive.LinearAlgebra`; uses `Archive/ListLemmas.lean`)

## Proposition

1. `solveAll` lists every solution at most once (`solveAll_nodup`).
2. `solveAll n S` is exactly the fixed enumeration `allRows n` filtered by the
   solution predicate (`solveAll_eq_filter`), so two systems with the same
   solution set list their solutions in the same order:
   `solveAll_eq_of_solves`. This is strictly stronger than the permutation
   statement `solveAll_perm_of_solves`.
3. Set-level cardinality: every duplicate-free list that enumerates exactly the
   solutions of a consistent system over `n` variables has `2 ^ (n - rank n S)`
   elements (`solution_count_set`, `solution_count_set_iff`,
   `solution_count_perm`).
4. Rank is a property of the solution set, not of the elimination run:
   solution-equivalent systems have equal rank (`rank_eq_of_perm`,
   `rank_eq_of_scale_one`, `rank_eq_of_addEq`, `rank_eq_of_solutions`), and
   `rank n S = n - log2 |solutions|` (`rank_eq_sub_log2`). The consistency
   hypothesis is necessary: `rank_eq_of_solutions_consistency_needed` is a
   formalized counterexample to the unconstrained form.

## Definitions and hypotheses

As in R-LA-05: `AllRowsLen S n`, and the consistency hypothesis for the counting
statements. `pow_two_injective` is the injectivity of powers of two in the
exponent, used to extract the rank from the count.

## Proof status

Complete.

## Lean evidence

`solveAll_nodup`, `solveAll_eq_filter`, `solveAll_eq_of_solves`,
`solution_count_set`, `rank_eq_of_solutions`, `rank_eq_sub_log2`,
`rank_eq_of_solutions_consistency_needed`.

## Limits

The set-level statements are phrased over duplicate-free lists rather than
`Finset`/`Set`, since no such library is available in the toolchain's core
library.
