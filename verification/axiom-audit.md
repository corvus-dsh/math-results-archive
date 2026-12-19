# Axiom audit

**Status: PASS** - no declaration in this archive depends on an axiom outside the
three standard Lean axioms, and `sorryAx` does not occur.

## Method

`scripts/axiom-audit.lean` contains one `#print axioms <fully qualified name>` line
for each of the 841 public declarations listed in `scripts/axiom-targets.txt`.
The output is reproducible:

```powershell
lake env lean scripts/axiom-audit.lean
```

## Result (2026-12-19, exit code 0)

| Measure | Count |
|---|---|
| Declarations audited | 841 |
| No axioms at all | 296 |
| Only standard axioms | 545 |
| Using `sorryAx` | 0 |
| Using any other axiom | 0 |

The distinct axiom sets that occur are:

- `[propext]`
- `[Quot.sound]`
- `[propext, Quot.sound]`
- `[propext, Classical.choice, Quot.sound]`

`Classical.choice` appears in 140 declarations (where a proposition is decided
classically). It is a standard Lean axiom, not an assumption specific to this
development.

## Source-level checks

The published Lean sources contain:

- no `axiom` declaration (the only occurrences of the word are in prose);
- no `sorry`, `admit`, `native_decide`, `unsafe`, `opaque`, `partial`,
  `implemented_by` or `extern`.
