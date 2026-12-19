# Build status

**Status: PASS**

| Field | Value |
|---|---|
| Date | 2026-12-19 |
| Toolchain | `leanprover/lean4:v4.36.0` (`lean-toolchain`) |
| Lean version | Lean 4.36.0, x86_64-w64-windows-gnu |
| Lake version | Lake 5.0.0-src+611c117 |
| Command | `lake build` |
| Working tree | A verified copy of this repository with no build output (cold build) |
| Result | `Build completed successfully (32 jobs)`, exit code `0` |
| Warnings | 41 (deprecated lemma names and unused `simp` arguments; no errors) |
| External packages | none (`lakefile.lean` has no `require`; the project is self-contained) |

## What was built

The 14 modules under `Archive/` (9 in `Archive/LinearAlgebra`, 1
`Archive/ListLemmas.lean`, 4 in `Archive/Combinatorics`) plus the root module
`Archive`.

## Reproduce

```powershell
# with the toolchain from lean-toolchain available on PATH
lake build
```
