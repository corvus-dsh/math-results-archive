# R-CO-01 · Bramble order is a lower bound on elimination width

**Status:** `LEAN_KERNEL_CHECKED` for the results listed below; the general hitting-set form is `OPEN` (see R-CO-05)
**Lean module:** `Archive/Combinatorics/Bramble.lean` (namespace `Archive.Combinatorics`, nested `SimpleGraph`, `Walk`)

## Proposition

A *bramble* is a finite family of pairwise touching walk-connected vertex sets.
Its *order* (the least size of a set hitting every member) is a lower bound on
the width of every elimination order: a width-`w` elimination order produces a
tree decomposition whose bags have `w + 1` vertices, and pairwise intersecting
subtrees share a bag.

Proved in this module:

1. adding edges never destroys a bramble, and the bramble order only improves
   (`Bramble.castLE`, `FillInPreservesBramble`);
2. a hitting set of size below the order contradicts the order
   (`not_orderAtLeast_of_hittingSet`);
3. for a clique `C` of the filled graph, the bramble of singletons has order
   `|C|`, so `|C| - 1 ≤ width` (`cliqueBramble_width_lower_bound`);
4. every clique of the filled graph has at most `width + 1` vertices
   (`clique_length_le_width_add_one`), and a clique with exactly `width + 1`
   vertices exists (`exists_clique_width_add_one`); hence the clique number of
   the filled graph is `width + 1`;
5. the hitting-set form implies the width form
   (`brambleWidthLowerBound_of_hittingSetBound`).

## Definitions and hypotheses

`SimpleGraph V` is an adjacency relation with symmetry; vertex sets are `List V`
(the core library has no `Finset`/`Multiset`). `width G σ` is the elimination
width of the order `σ`, defined through the interface of `x` with the remaining
vertices (`width_cons`, `interface_length_le_width`).

## Proof status

Items 1-5 are complete. The general statement `BrambleHittingSetBound G σ`
(i.e. the bramble--treewidth inequality in hitting-set form) is stated and is
**not proved** in this module; see R-CO-02, R-CO-03 and R-CO-05.

## Lean evidence

`BrambleTouching`, `FillInPreservesBramble`, `not_orderAtLeast_of_hittingSet`,
`cliqueBramble_width_lower_bound`, `clique_length_le_width_add_one`,
`exists_clique_width_add_one`, `brambleWidthLowerBound_of_hittingSetBound`.

## Limits

The proof of the general bound needs the Helly property of the subtrees of the
elimination forest, which is developed in R-CO-02 and R-CO-03.
