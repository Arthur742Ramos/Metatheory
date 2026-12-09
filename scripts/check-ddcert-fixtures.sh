#!/usr/bin/env bash
# Read-only smoke regression for the `ddcert` certificate checker.
#
# Runs `lake exe ddcert` on every committed certificate fixture and checks the
# verdict: positive fixtures must print `ok:` and exit 0; negative fixtures
# must exit non-zero with the expected kind of failure (`check failed` for a
# well-formed but invalid certificate, `parse failed` for malformed JSON).
#
# Unlike scripts/regenerate-decreasing-diagrams-artifacts.sh, this script
# never modifies tracked files, so it can run against published snapshots.
# (`lake build ddcert` may still write build outputs under the git-ignored
# .lake/ directory.)
#
# Usage: scripts/check-ddcert-fixtures.sh
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

ART=artifacts/decreasing-diagrams
pass=0
fail=0

lake build ddcert >/dev/null || { echo "lake build ddcert failed" >&2; exit 1; }

# expect <accept|check-failed|parse-failed> <ddcert args...>
expect() {
  local want="$1"; shift
  local out status
  out="$(lake exe ddcert "$@" 2>&1)"
  status=$?
  local got
  if [ "$status" -eq 0 ] && grep -q '^ok:' <<<"$out"; then
    got=accept
  elif [ "$status" -ne 0 ] && grep -q '^check failed:' <<<"$out"; then
    got=check-failed
  elif [ "$status" -ne 0 ] && grep -q '^parse failed' <<<"$out"; then
    got=parse-failed
  else
    got="unexpected(exit=$status)"
  fi
  if [ "$got" = "$want" ]; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL: ddcert $* -> $got (expected $want)" >&2
    echo "$out" | sed 's/^/    /' >&2
  fi
}

# Typed internal artifacts (checked against the Lean-defined relation).
expect accept check-example "$ART/example.json"
for f in "$ART"/family-*.json; do
  n="${f##*/family-}"; n="${n%.json}"
  expect accept check-family "$n" "$f"
done

# Self-contained external artifacts: hand-written benchmarks and generated family.
for f in "$ART"/external/*.json "$ART"/external-family/*.json; do
  case "$f" in
    *.raw.json) expect accept check-external-raw "$f" ;;
    *)          expect accept check-external "$f" ;;
  esac
done

# Negative fixtures: every one must be rejected, for the expected reason.
for f in "$ART"/negative/*.json "$ART"/external-family-negative/*.json; do
  case "$f" in
    */malformed.json) expect parse-failed check-external "$f" ;;
    *.raw.json)       expect check-failed check-external-raw "$f" ;;
    *)                expect check-failed check-external "$f" ;;
  esac
done

# Hand-written README examples.
expect accept       check-external examples/ddcert/tiny-ok.json
expect check-failed check-external examples/ddcert/scope-limit-rejected.json

echo "ddcert fixtures: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
