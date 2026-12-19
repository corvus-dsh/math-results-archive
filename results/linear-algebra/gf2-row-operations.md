# R-LA-03 · Elementary row operations preserve solution sets over GF(2)

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Matrix.lean` (namespace `Archive.LinearAlgebra`)

## Proposition

A linear system over `GF(2)` is a finite list of equations `(row, rhs)`, and
`Solves S x` is the conjunction of `dot row x = rhs` over the equations. The
elementary row operations preserve the solution set:

- **E2 (permutation):** `Solves S x` depends only on the multiset of equations
  (`solves_perm`), and an executable exchange of two equations is a permutation
  (`swap_perm`, `solves_swap`);
- **E1 (scaling):** scaling an equation by `one` preserves solutions
  (`solves_scale_one`); scaling by `zero` does **not** (`solves_scale_zero_not_iff`,
  with the one-directional `solves_scale_zero_mp` recorded separately);
- **E3 (adding one equation into another):** preserves the solution set
  (`solves_addEq`), with the length condition made explicit
  (`solves_addEq_length_needed`).

## Definitions and hypotheses

`Row`, the assignment and the column vector are all `List GF2`; `dot`, `rowAdd`,
`zip` and `zipWith` truncate to the shorter operand, so the theorems carry
explicit length hypotheses (`AllRowsLen S n`, `x.length = n`).

A length-indexed layer is added on top: `Vec2 n` is a list with a proof of
exactly `n` entries, `Mat2 n` a list of such rows, and `System2 n` a system whose
equations all have width `n`. There, `zip`, `rowAdd` and `dot` are total and need
no length side conditions (`dot_take_eq`, `solves_take_iff`,
`solves2_iff_solves`, `solves2_iff_solves_take`, `solves2_ofSystem_iff`).

## Proof status

Complete.

## Lean evidence

`solves_perm`, `solves_scale_one`, `solves_scale_zero_not_iff`, `solves_addEq`,
`solves_swap`, `solves2_iff_solves`.

## Limits

The failure of E1 for the zero scalar is recorded, not hidden: over the
two-element field the only invertible scaling is the identity.
