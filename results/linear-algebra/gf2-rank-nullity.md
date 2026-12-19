# R-LA-05 · Witness search, rank and rank-nullity over GF(2)

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Rank.lean` (namespace `Archive.LinearAlgebra`, nested `GF2Span` for the rank bridge)

## Proposition

The recursive solver peels one column at a time: with no pivot in the column the
variable is free and both values extend a solution; with a pivot present the
pivot row determines the variable from the remaining ones. Then:

1. `findWitness` is a decision/witness procedure that never enumerates
   assignments: it is **sound** and **complete** (`findWitness_sound`,
   `findWitness_complete`);
2. `solveAll` enumerates the whole solution space (`solveAll_spec`);
3. for a consistent system over `n` variables,
   `(solveAll n S).length = 2 ^ (n - rank n S)` (`solution_count`) - rank-nullity;
4. the pivot rank is the dimension of the row space,
   `rank n S = spanDim n (S.map (fun e => e.1))` (`rank_eq_spanDim`);
5. row rank equals column rank,
   `spanDim n M = spanDim M.length (columns M n)` (`spanDim_eq_spanDim_columns`).

## Definitions and hypotheses

`System` is a finite list of equations; `AllRowsLen S n` says every row has
length `n`; `rank n S` counts the pivots of one elimination run. The consistency
hypothesis `∃ x, x.length = n ∧ Solves S x` is required for `solution_count`.

## Proof status

Complete.

## Proof idea

The rank bridge follows the recursion of `rank`: a zero leading column lifts the
row family by a zero head, and a pivot splits off one dimension because adding
the pivot row into the others does not change the span. The column-rank bound
uses a basis of the row space: every row is a combination of the basis, so the
indicator vectors of the basis members span every column; transposing twice
(`columns_columns`) gives the reverse inequality.

## Lean evidence

`findWitness_sound`, `findWitness_complete`, `solveAll_spec`, `solution_count`,
`rank_le`, `rank_eq_spanDim`, `spanDim_eq_spanDim_columns`.

## Limits

`solution_count` is a statement about the list `solveAll`; the set-level
cardinality is in R-LA-06.
