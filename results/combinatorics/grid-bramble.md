# R-CO-04 · The grid bramble: order `k` in the `k × k` grid

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/Combinatorics/BrambleGrid.lean` (namespace `Archive.Combinatorics`, nested `Grid`)

## Proposition

In the `k × k` grid graph (`k > 0`):

1. the family of *crosses* - the union of a row and a column - is a bramble
   (`gridBramble`, `boxBramble`), and its order is at least `k`
   (`order_gridBramble`, `order_boxBramble`);
2. consequently every elimination order has width at least `k - 1`
   (`grid_width_lower_bound`);
3. the left-right separator number of the grid is exactly `k`: at least `k`
   (`separator_cols_length_ge`, `length_ge_of_separates_rows`) and attained by an
   interior column (`exists_separator_cols_length_eq`, `boxColumn_separates`);
4. the same holds for grid minors (`order_minorBramble`).

## Definitions and hypotheses

The grid lives on `Nat × Nat` restricted to the box `InBox k p := p.1 < k ∧ p.2 < k`;
`Box k` is the finite subtype used when an enumeration of all vertices is needed.
A cross is `row k i ++ col k j`, and every two crosses meet.

## Proof status

Complete.

## Proof idea

Every two crosses meet (the row of one meets the column of the other), so the
family is pairwise touching. Every hitting set has at least `k` vertices: if it
misses a row it must meet every column, and otherwise it meets every row. The
crosses are connected inside themselves (`cross_walkConnected`,
`boxCross_inducedConnected`), which lets R-CO-02/R-CO-03 apply.

## Lean evidence

`order_gridBramble`, `order_boxBramble`, `grid_width_lower_bound`,
`order_minorBramble`, `separator_cols_length_ge`, `exists_separator_cols_length_eq`.

## Limits

The vertex type of the infinite grid is infinite, which is fine for the bramble
and its order (`OrderAtLeast` quantifies over hitting sets, not over an
enumeration); the transfer to an elimination width additionally needs an
enumeration `σ` of *all* vertices, which is why the finite box `Box k` is
introduced.
