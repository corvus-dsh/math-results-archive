# Scripts

| Script | Purpose |
|---|---|
| `verify.ps1` | Build the library and run the axiom audit |
| `axiom-audit.lean` | One `#print axioms` per public declaration (generated) |
| `axiom-targets.txt` | The fully qualified names audited (generated) |

The audit checks that no declaration under `Archive` depends on an axiom outside
the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
that `sorryAx` does not occur.
