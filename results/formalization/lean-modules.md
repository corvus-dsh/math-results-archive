# Formalization index

The published Lean modules, all kernel-checked in this repository
(`verification/build-status.md`). The exact list of audited declarations is
`scripts/axiom-targets.txt` (841 entries).

## `Archive/LinearAlgebra` - GF(2) linear algebra

| Module | Contents |
|---|---|
| `GF2.lean` | The two-element field: operations, field laws, non-degeneracy |
| `GF2Linear.lean` | Dot products, span, independence, Steinitz exchange, basis, dimension, transpose |
| `GF2Matrix.lean` | Matrices, elementary row operations, length-indexed vectors and systems |
| `GF2Elim.lean` | Gaussian elimination preserving solution sets |
| `GF2Rank.lean` | Witness search, rank-nullity, row rank = column rank |
| `GF2Poly.lean` | The polynomial ring GF(2)[y] |
| `GF2Nodup.lean` | Canonical duplicate-free enumeration, set-level cardinality |
| `GF2Cert.lean` | Kernel coset, contradiction certificates, bit cost |
| `GF2CertOps.lean` | Operational semantics for the bit operations |

## `Archive/Combinatorics` - brambles and elimination width

| Module | Contents |
|---|---|
| `Bramble.lean` | Brambles, hitting sets, order, elimination width, clique certificates |
| `BrambleHelly.lean` | Helly property of the elimination forest |
| `BrambleInducedConnected.lean` | The bramble bound for induced-connected parts |
| `BrambleGrid.lean` | Grid bramble, width lower bound, separator number of the grid |

## `Archive`

| Module | Contents |
|---|---|
| `ListLemmas.lean` | Generic list lemmas (cardinality, `flatMap`, sums) |
