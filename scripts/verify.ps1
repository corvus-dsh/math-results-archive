# Verify this archive: kernel build + axiom audit.
# Requires the Lean toolchain pinned in ../lean-toolchain on PATH (or elan).
$ErrorActionPreference = 'Stop'
Push-Location (Split-Path -Parent $PSScriptRoot)
try {
  lake build
  if ($LASTEXITCODE -ne 0) { "BUILD FAILED (exit $LASTEXITCODE)"; exit $LASTEXITCODE }
  "build: OK"
  lake env lean scripts/axiom-audit.lean
  if ($LASTEXITCODE -ne 0) { "AXIOM AUDIT FAILED (exit $LASTEXITCODE)"; exit $LASTEXITCODE }
  "axiom audit: OK"
} finally {
  Pop-Location
}
