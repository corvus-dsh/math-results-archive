# R-LA-08 · An operational semantics for the solver's bit operations

**Status:** `LEAN_KERNEL_CHECKED` (the machine theorems); the charge model is shown *not* to be tight
**Lean module:** `Archive/LinearAlgebra/GF2CertOps.lean` (namespace `Archive.LinearAlgebra`)

## Proposition

A step relation for the structural search, with a cost index counting elementary
bit operations:

- `XorRun g p g' k` - `k` single-bit XORs turn the coefficient row `g` into `g'`
  using the pivot row `p`, following `rowAdd` bit by bit and stopping when either
  row is exhausted;
- `ElimRun p S out k` - the elimination pass, one head test per row and one XOR
  pass per pivoted row;
- `ScanRun skipped rest res k` - the pivot scan, one head test per row examined;
- `ColRun S res k` - one column step;
- `SolveRun n S k` - the whole search.

Then `colRun_spec` and `solveRun_spec` say that a run of `k` elementary bit
operations computes exactly the corresponding step (resp. the whole search) and
that `k` is exactly the cost index; `opsSolve_le_bitOpsSolveFaithful` says the
whole run is dominated by the faithful charge, hence by `O(m n²)`.

## What is *not* proved, and why

These are not open obligations: the statements are **false** and are refuted by
formalized examples.

| Claim | Status | Evidence |
|---|---|---|
| `steps = charge` | refuted | `charge_not_tight` |
| `charge ≤ steps` | refuted | same example |
| the charge dominates the machine once the right-hand-side XOR is charged | refuted | `rhsXor_exceeds_charge` |

The reason is structural: the charge budgets one XOR pass for every row, but only
rows *after* the pivot can have head one, and the pivot scan's head tests trade
off against them. The right-hand-side XOR performed by `eqAdd` is a state change
of the machine but is not part of the cost index, because the charge model counts
coefficient bit operations only.

## Lean evidence

`colRun_spec`, `solveRun_spec`, `colCost_le_charge`,
`opsSolve_le_bitOpsSolveFaithful`, `charge_not_tight`, `rhsXor_exceeds_charge`.

## Limits

The gap between the charge model and the code is documented as a mismatch, not
as a missing proof.
