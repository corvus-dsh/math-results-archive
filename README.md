# Mathematical Results Archive

Selected formalized mathematical results, counterexamples, and reproducibility records.

This repository archives **individual, self-contained mathematical results** that
have been formalized in Lean 4, together with the source modules that the Lean
kernel checks. Each note states a proposition, its definitions and hypotheses, its
proof status, the Lean module that checks it, and the limits of what has been
verified.

## Layout

| Path | Contents |
|---|---|
| `RESULTS.md` | Index of every result with its identifier and status |
| `results/` | Per-topic result notes (statement, proof idea, evidence, limits) |
| `Archive/` | Lean 4 sources of the published formalizations |
| `verification/` | Build status, axiom audit and reproducibility records |
| `research-log/` | Edited, dated research notes |
| `scripts/` | Build and audit scripts |

## Status vocabulary

Every result carries exactly one status:

| Status | Meaning |
|---|---|
| `LEAN_KERNEL_CHECKED` | The stated proposition is checked by the Lean kernel from the published sources |
| `FORMALIZED_PARTIAL` | Part of the statement is formalized; the missing part is named |
| `COUNTEREXAMPLE_FORMALIZED` | A formalized counterexample to a stated claim |
| `CONJECTURE` | Stated but not proved |
| `EXTERNAL_CLAIM_UNVERIFIED` | A claim from outside this archive, not independently checked here |
| `OPEN` | A question with no answer yet |
| `BLOCKED` | Cannot be assessed or published without further review |
| `UNVERIFIED` | No kernel evidence |

## Building

```
lake build
```

The toolchain is pinned in `lean-toolchain`. No external dependencies are used;
the project has no package requirements.

## Axioms

The published modules use no `axiom` declarations and no `sorry`. The audit in
`verification/axiom-audit.md` records the exact check.

## License

No license has been chosen for this repository yet. Absent a license, default
copyright applies; do not assume permission to reuse the material.
