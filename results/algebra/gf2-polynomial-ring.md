# R-AL-01 · The polynomial ring GF(2)[y]

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2Poly.lean` (namespace `Archive.LinearAlgebra`)

## Proposition

Polynomials over `GF(2)` in one indeterminate, represented by their coefficient
function `Nat → GF2`, form a commutative ring:

- `pAdd` - coefficientwise XOR;
- `pSh` - multiplication by `y`, a one-step shift;
- `pMul` - convolution, the coefficient of `y^n` being the XOR-sum over
  `k + l = n` of `P k * Q l`;
- `pMon r` = `y^r`, `pOne` = `y^0`.

Proved: `pAdd` is a commutative associative group with zero and self-inverse
(`pAdd_comm`, `pAdd_assoc`, `pAdd_zero`, `pAdd_self`), `pMul` is commutative and
associative and distributes over `pAdd` (`pMul_comm`, `pMul_assoc`, `pMul_add`),
and `pOne` is its unit (`pOne_pMul`).

## Definitions and hypotheses

A polynomial is its coefficient function; finite support is not baked into the
type, since every polynomial that occurs is finitely supported by construction
(finite sums of shifted monomials).

## Proof status

Complete.

## Proof idea

The ring laws are proved from the XOR-sum lemmas (`xorSum_append`, `xorSum_perm`,
`xorSum_map_add`, `xorSum_map_mul_left/right`), so nothing beyond the
two-element field is assumed. Associativity of convolution is a reindexing of the
double sum (`tri_swap`).

## Lean evidence

`pMul_comm`, `pMul_assoc`, `pMul_add`, `pOne_pMul`, `shIter_comp`.

## Limits

Because polynomials are functions rather than lists, nothing in this module establishes
extensionality of polynomials from their evaluations; the ring laws are proved
directly on coefficients.
