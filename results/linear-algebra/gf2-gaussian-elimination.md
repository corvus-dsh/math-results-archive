# R-LA-04 · Gaussian elimination over GF(2) preserves solution sets

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Elim.lean` (namespace `Archive.LinearAlgebra`)

## Proposition

A system is normalized column by column: the first equation with a one in the
leading column becomes the pivot, it is added into every other equation with a
one there, and the column is dropped from every row before recursing. Every
transformation is an equality of solution sets, in both directions
(`solves_elimCol`), so the witness and the count obtained from the normalized
system are statements about the original one.

## Definitions and hypotheses

The elimination is defined on `System` (lists of `(row, rhs)`), with the length
invariant `AllRowsLen S n` maintained through the recursion
(`AllRowsLen_tails`, `AllRowsLen_map`).

## Proof status

Complete.

## Lean evidence

- `takePivot_some_perm`: the pivot extraction is a permutation of the system;
- `solves_map_elimAgainst`, `solves_elimAgainst_main`: the elimination pass
  preserves the solution set;
- `solves_elimCol`: one full column step preserves the solution set;
- `elimStep_some_spec`: the recursive step's specification.

## Limits

The development is a functional implementation over lists; no complexity bound
is claimed for it here (the bit-cost bounds are in R-LA-07 and R-LA-08).
