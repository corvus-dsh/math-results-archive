# Results index

Every entry has exactly one status (see the vocabulary in `README.md`), a Lean
module under `Archive/`, and a note under `results/` with the full statement,
hypotheses, proof idea, evidence and limits.

## Linear algebra over GF(2)

| ID | Result | Status | Lean module | Note |
|---|---|---|---|---|
| R-LA-01 | The two-element field GF(2) | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2.lean` | [gf2-field](results/linear-algebra/gf2-field.md) |
| R-LA-02 | Span, independence, basis and dimension | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Linear.lean` | [gf2-span-dimension](results/linear-algebra/gf2-span-dimension.md) |
| R-LA-03 | Elementary row operations preserve solution sets; E1 fails for the zero scalar | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Matrix.lean` | [gf2-row-operations](results/linear-algebra/gf2-row-operations.md) |
| R-LA-04 | Gaussian elimination preserves solution sets | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Elim.lean` | [gf2-gaussian-elimination](results/linear-algebra/gf2-gaussian-elimination.md) |
| R-LA-05 | Witness search, rank, rank-nullity, row rank = column rank | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Rank.lean` | [gf2-rank-nullity](results/linear-algebra/gf2-rank-nullity.md) |
| R-LA-06 | The solution enumeration is canonical and duplicate-free | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Nodup.lean` | [gf2-canonical-enumeration](results/linear-algebra/gf2-canonical-enumeration.md) |
| R-LA-07 | Kernel structure, contradiction certificates, bit cost | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Cert.lean` | [gf2-certificates-bit-cost](results/linear-algebra/gf2-certificates-bit-cost.md) |
| R-LA-08 | Operational semantics of the solver's bit operations; the charge model is not tight | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2CertOps.lean` | [gf2-bit-cost-machine](results/linear-algebra/gf2-bit-cost-machine.md) |

## Algebra

| ID | Result | Status | Lean module | Note |
|---|---|---|---|---|
| R-AL-01 | The polynomial ring GF(2)[y] | `LEAN_KERNEL_CHECKED` | `Archive/LinearAlgebra/GF2Poly.lean` | [gf2-polynomial-ring](results/algebra/gf2-polynomial-ring.md) |

## Combinatorics

| ID | Result | Status | Lean module | Note |
|---|---|---|---|---|
| R-CO-01 | Bramble order is a lower bound on elimination width (clique case and reduction) | `LEAN_KERNEL_CHECKED` | `Archive/Combinatorics/Bramble.lean` | [bramble-width-certificates](results/combinatorics/bramble-width-certificates.md) |
| R-CO-02 | The Helly property of the elimination forest | `LEAN_KERNEL_CHECKED` | `Archive/Combinatorics/BrambleHelly.lean` | [elimination-forest-helly](results/combinatorics/elimination-forest-helly.md) |
| R-CO-03 | The bramble hitting-set bound for induced-connected parts | `LEAN_KERNEL_CHECKED` | `Archive/Combinatorics/BrambleInducedConnected.lean` | [elimination-forest-helly](results/combinatorics/elimination-forest-helly.md) |
| R-CO-04 | The grid bramble has order `k`; the grid separator number is `k` | `LEAN_KERNEL_CHECKED` | `Archive/Combinatorics/BrambleGrid.lean` | [grid-bramble](results/combinatorics/grid-bramble.md) |

## Open problems

| ID | Question | Status |
|---|---|---|
| R-CO-05 | Does the bramble hitting-set bound hold for bramble parts that are walk-connected but not induced-connected? The known obstruction is recorded in R-CO-02's note. | `OPEN` |

## Status summary

| Status | Count |
|---|---|
| `LEAN_KERNEL_CHECKED` | 13 |
| `OPEN` | 1 |
| `FORMALIZED_PARTIAL` | 0 |
| `CONJECTURE` | 0 |
| `BLOCKED` | 0 |
| `UNVERIFIED` | 0 |
