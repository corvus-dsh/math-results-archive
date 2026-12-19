# Reproducibility

## What can be reproduced

Everything in this repository: the Lean sources are complete, the project has no
external package dependencies, and the toolchain is pinned.

```powershell
# 1. use Lean 4.36.0 (see lean-toolchain)
# 2. build
lake build
# 3. audit axioms
lake env lean scripts/axiom-audit.lean
```

Expected: `Build completed successfully`, and an audit run with exit code 0 that
reports no `sorryAx` and no axiom outside `propext`, `Classical.choice`,
`Quot.sound`.

## Scope

Every result stated in `RESULTS.md` is backed by sources in this repository and
is checked by the kernel here. Results that are not listed are simply not part of
this archive, and no claim is made about them.

## Integrity

`MANIFEST.sha256` lists the SHA-256 of every published file (except itself).
