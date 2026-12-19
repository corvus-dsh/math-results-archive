# R-LA-02 · Span, independence, basis and dimension over GF(2)

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Linear.lean` (namespace `Archive.LinearAlgebra`, nested `GF2Span`)

## Proposition

For families of row vectors over `GF(2)` of a common length `n`:

1. the row sum `sumRows n` is invariant under permutations of the family;
2. the span of a family is closed under addition, using the symmetric difference
   of the witnesses as the new witness;
3. a vector may be prepended to an independent family exactly when it is outside
   the span of that family (Steinitz exchange);
4. the greedy scan produces a maximal independent sublist, its length
   `spanDim n S` is the dimension of the span, and any two maximal independent
   sublists have the same length;
5. the span is nested by dimension, and transposing a matrix twice returns it
   (`columns_columns`).

## Definitions and hypotheses

Rows are plain lists and the row sum truncates to the shorter operand, so every
vector-space statement carries the invariant `AllLen M n` (all rows have length
`n`). `InSpan n S v` is a decidable finite search over the sublists of `S`.

## Proof status

Complete. The mathematical core is the parity lemma
`sumRows_append_eq_sumRows_symmDiff`: over `GF(2)` the sum of `T1 ++ T2`
depends only on each vector's parity of occurrence, hence equals the sum over
the symmetric difference. This is what makes the span closed under addition,
since over `GF(2)` a repeated vector cancels.

## Lean evidence

`dot_append_right`, `rowAdd_assoc`, `sumRows_perm`, `linearIndependent_cons_iff`,
`maximalIndependent_length_eq`, `columns_columns`.

## Limits

The development avoids any `Finset`/`Set` library (none is available in the
toolchain's core library), so statements are phrased over `List` with explicit
duplicate-freeness hypotheses.
