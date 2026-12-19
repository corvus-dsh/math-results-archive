# R-LA-01 · The two-element field GF(2)

**Status:** `LEAN_KERNEL_CHECKED`
**Lean module:** `Archive/LinearAlgebra/GF2.lean` (namespace `Archive.LinearAlgebra.GF2`)

## Proposition

The two-element set `GF2 := Bool`, with addition `xor`, multiplication `&&`,
negation the identity, zero `false` and one `true`, satisfies the field axioms:
commutativity, associativity and distributivity, additive inverses, multiplicative
identity, and the non-degeneracy `zero ≠ one`. Every non-zero element is invertible.

## Definitions and hypotheses

No typeclass instances are assumed or declared: the operations are plain
definitions on `Bool`, and every law is a theorem about those definitions.

## Proof status

Complete: all field axioms are proved by case analysis on the two elements.

## Key results

| Theorem | Statement |
|---|---|
| `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc` | commutativity and associativity of `xor` and `&&` |
| `left_distrib`, `right_distrib` | distributivity |
| `add_neg`, `add_left_neg` | every element is its own additive inverse |
| `zero_ne_one` | the two elements are distinct |
| `eq_zero_or_one` | there are exactly two elements |
| `exists_mul_inv` | every non-zero element has a multiplicative inverse |

## Limits

The algebraic structures of the development are plain definitions rather than
typeclass instances, so downstream files state their laws explicitly instead of
relying on instance resolution.
