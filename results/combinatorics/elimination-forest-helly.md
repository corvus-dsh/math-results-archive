# R-CO-02 · The Helly property of the elimination forest

**Status:** `LEAN_KERNEL_CHECKED` for the results below; the general bound remains `OPEN` (R-CO-05)
**Lean modules:** `Archive/Combinatorics/BrambleHelly.lean`, `Archive/Combinatorics/BrambleInducedConnected.lean` (namespace `Archive.Combinatorics`)

## Proposition

R-CO-01 reduces the general bramble-width inequality to two ingredients: the
bags `x :: interface x` of an elimination order are cliques, and the subtrees of
the elimination forest have the Helly property. These modules supply the second.

Main objects:

- `bagOf G σ x` - the bag of `x` in the elimination order `σ`;
- `chain G σ x` - the ancestors of `x` in the elimination forest;
- `Rooted T r` - `T` is star-shaped from `r`: every `x ∈ T` has the whole chain
  segment from `x` to `r` inside `T`.

Results:

1. `rooted_helly`: a family of pairwise intersecting rooted subtrees has a common vertex.
2. `exists_bag_hitting_of_rooted`: if for every bramble part the bags meeting it
   form a rooted subtree, one bag hits every part.
3. `brambleHittingSetBound_of_rooted`: under a nodup order that enumerates every
   vertex and the rootedness hypothesis, the bramble hitting-set bound holds.
4. `not_brambleHittingSetBound_incomplete`: without `∀ v, v ∈ σ` the bound is
   **false** - a concrete bramble of the edge graph on `Bool` with the one-vertex
   order `[true]` has width `0` but its parts `[true]`, `[false]` cannot be hit by
   one vertex.
5. `brambleHittingSetBound_of_inducedConnectivity` (in `BrambleInducedConnected.lean`): for
   bramble parts that are connected inside themselves -
   `InducedConnected H b`, every two vertices of `b` joined by a walk staying
   inside `b` - the rootedness holds, and therefore some hitting set has at most
   `width + 1` vertices.

## Definitions and hypotheses

`Rooted`, `bagsMeeting`, `InducedConnected`, and walks represented by vertex
lists (`ChainAdj`, `WalkIn`).

## Proof status

Items 1-5 are complete.

## Lean evidence

`rooted_helly`, `exists_bag_hitting_of_rooted`, `brambleHittingSetBound_of_rooted`,
`not_brambleHittingSetBound_incomplete`, `rooted_bagOf`, `rooted_union`,
`brambleHittingSetBound_of_inducedConnectivity`.

## Limits

`Bramble.Connected` only asks for a walk between two vertices of a part, and that
walk may leave the part; for such a part the bags meeting it need not be rooted.
A concrete obstruction is documented in the source: with edges `a - p`, `b - p`
and order `[a, b, p]`, the part `{a, b}` is walk-connected but the bags meeting it
are the two leaves of the chain `a - p - b`, which is not a subtree. This is
exactly why item 5 assumes induced connectivity.
