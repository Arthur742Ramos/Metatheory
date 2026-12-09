# Reproducibility and citation

This page lists the commands that rebuild the development, re-check the
artifacts, and audit axioms. Each one was run against commit `70bae84` while
these docs were written. It also explains how to cite the work and records a
cleanup plan for generated files.

## Contents

- [Build](#build)
- [Sorry and axiom audit](#sorry-and-axiom-audit)
- [Checking this map](#checking-this-map)
- [Re-checking and regenerating artifacts](#re-checking-and-regenerating-artifacts)
- [Citing this work](#citing-this-work)
- [Generated files: cleanup plan](#generated-files-cleanup-plan)
- [Not verified in this pass](#not-verified-in-this-pass)

## Build

| Item | Value |
|---|---|
| Toolchain | `leanprover/lean4:v4.24.0` ([`lean-toolchain`](../lean-toolchain)) |
| Lake dependencies | none ([`lake-manifest.json`](../lake-manifest.json) has `"packages": []`) |
| Library target | `Metatheory`, root [`Metatheory.lean`](../Metatheory.lean), 161 modules |
| Executable target | `ddcert`, root [`Ddcert.lean`](../Ddcert.lean) |

```bash
lake build Metatheory ddcert
```

On a clean checkout this prints `Build completed successfully (176 jobs).`
With 4 cores it took about 45 s wall-clock, excluding the toolchain download.
The build output includes `info:` lines from `Metatheory/Metrics.lean`, which
is a file of `#check` commands. They are not warnings.

These docs name the targets explicitly. A bare `lake build` builds whatever the
`defaultTargets` field of the checked-out [`lakefile.toml`](../lakefile.toml)
lists, and that field differs between commits. The explicit command builds the
same two targets either way. To see what bare `lake build` would build on your
checkout, run:

```bash
grep -n defaultTargets lakefile.toml   # no output: the field is not set
```

The following call bare `lake build`, so what they compile also depends on that
field:

- the root README build instructions;
- [`scripts/check.sh`](../scripts/check.sh) and `scripts/check.ps1`;
- `.github/workflows/ci.yml`;
- `.github/workflows/lean_action_ci.yml` (the `lean-action` default).

The artifact scripts call `lake build Metatheory ddcert` explicitly.

## Sorry and axiom audit

The text checks in `scripts/check.sh` (no `sorry`, `admit`, `axiom` or
`constant` in `.lean` files) do pass. Text checks do not show which axioms a
theorem uses, so build the targets explicitly and run `#print axioms`:

```bash
lake build Metatheory ddcert
cat > /tmp/Axioms.lean <<'EOF'
import Metatheory
#print axioms Rewriting.confluent_of_locallyDecreasing
#print axioms Rewriting.CompressedRawCertifiedLocallyDecreasing.confluent_of_selfContainedCheck_eq_true
#print axioms Metatheory.RewritingFamily.step_confluent
#print axioms Metatheory.RewritingExternalFamily.compressed5_confluent
#print axioms Metatheory.RewritingFamily.step5_confluent_via_file
#print axioms Metatheory.Lambda.confluence
#print axioms Metatheory.STLC.strong_normalization
#print axioms Metatheory.SystemF.strong_normalization
#print axioms Metatheory.SystemF.confluence
#print axioms Metatheory.TRS.FirstOrder.confluent_of_terminating_criticalPairsJoinable
EOF
lake env lean /tmp/Axioms.lean
```

Observed output with `Lean (version 4.24.0, x86_64-unknown-linux-gnu, commit
797c613eb9b6d4ec95db23e3e00af9ac6657f24b, Release)`, summarized (axioms in the
order Lean prints them):

| Theorem | Axioms |
|---|---|
| `Rewriting.confluent_of_locallyDecreasing` | none |
| `…confluent_of_selfContainedCheck_eq_true` (compressed) | `propext`, `Quot.sound` |
| `Metatheory.RewritingFamily.step_confluent` | `propext`, `Quot.sound` |
| `Metatheory.RewritingExternalFamily.compressed5_confluent` | `propext`, **`Lean.ofReduceBool`, `Lean.trustCompiler`**, `Quot.sound` |
| `Metatheory.RewritingFamily.step5_confluent_via_file` | `propext`, `Classical.choice`, **`Lean.ofReduceBool`, `Lean.trustCompiler`**, `Quot.sound` |
| `Metatheory.Lambda.confluence` | `propext`, `Quot.sound` |
| `Metatheory.STLC.strong_normalization` | `propext`, `Quot.sound` |
| `Metatheory.SystemF.strong_normalization` | `propext`, `Classical.choice`, `Quot.sound` |
| `Metatheory.SystemF.confluence` | `propext`, `Quot.sound` |
| `Metatheory.TRS.FirstOrder.confluent_of_terminating_criticalPairsJoinable` | `propext`, `Quot.sound` |

The two file-backed theorems are the ones proved with `native_decide`. Their
exact output under Lean 4.24.0 was:

```text
'Metatheory.RewritingExternalFamily.compressed5_confluent' depends on axioms: [propext,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
'Metatheory.RewritingFamily.step5_confluent_via_file' depends on axioms: [propext,
 Classical.choice,
 Lean.ofReduceBool,
 Lean.trustCompiler,
 Quot.sound]
```

`Lean.ofReduceBool` and `Lean.trustCompiler` are how Lean 4.24.0 records trust
in compiled evaluation. Other Lean versions were not checked, and may report
`native_decide` differently, so rerun the audit after any toolchain change.
Fourteen files under `Metatheory/` use `native_decide`
(`grep -rln native_decide Metatheory`). Only the two theorems above were
audited. Check each theorem you cite with `#print axioms` rather than inferring
its axioms from the file it lives in.

## Checking this map

Every fully qualified name in [`theorem-map.md`](theorem-map.md) and the other
pages here resolves with `#check`. They were checked by generating a file of
`#check @Name` lines (under `open Rewriting Metatheory`, so partially qualified
names such as `RewritingFamily.step_confluent` are included) and running
`lake env lean` on it. In the latest pass that was 61 constant names, all
resolved; the four module or namespace names (`Metatheory.Basic`,
`Metatheory.Lambda`, `Metatheory.Metrics`, `Metatheory.RewritingExternalFamily`)
were excluded. The five Lean code blocks that start with `import Metatheory`
were each compiled as written, without errors. Every relative link and
`#anchor` in these pages was checked against the files and their headings.
Module counts and the "parked" status come from counting the constants each module contributes to
the compiled environment, not from reading comments.

## Re-checking and regenerating artifacts

The fastest check, which reads the committed files and writes nothing:

```bash
D=artifacts/decreasing-diagrams
for b in $(lake exe ddcert list-external-benchmarks); do
  lake exe ddcert check-external     $D/external/$b.json
  lake exe ddcert check-external-raw $D/external/$b.raw.json
done
lake exe ddcert check-external $D/external-family/family-100.json
for f in $D/negative/*.json $D/external-family-negative/*.json; do
  case $f in *.raw.json) c=check-external-raw;; *) c=check-external;; esac
  if lake exe ddcert $c "$f" >/dev/null 2>&1; then echo "UNEXPECTED ACCEPT $f"; fi
done
```

Every positive artifact prints `ok: …`, and the loop over negatives prints
nothing.

Full regeneration **overwrites tracked files**, so run it on a clean tree or a
scratch worktree, then inspect `git diff`:

```bash
git worktree add --detach ../mt-regen HEAD && cd ../mt-regen
scripts/regenerate-decreasing-diagrams-artifacts.sh 20 100   # match the committed ranges
git diff --stat
```

The committed corpus has internal family `0..20` and external family `0..100`.
The script's defaults are `20 20`. Run with defaults, it rewrites
`external-family/stats.csv` and `roundtrip.csv` for `n ≤ 20` only, which would
look like lost data in a diff. The `*_us` timing columns in the CSVs always
change between runs.

Observed in this pass, with a default (`20 20`) run in a scratch worktree
(about 46 s): every tracked `.json` artifact was byte-identical, and only the
four CSVs changed. Excluding the `*_us` columns, the CSV rows were identical
wherever both versions had a row. The external-family CSVs went from 101 rows
to 21.

`scripts/prepare-wpte-2026.sh` additionally builds a workshop bundle under
`artifacts/decreasing-diagrams/wpte-2026/`. It was not run in this pass.

## Citing this work

The repository has no `CITATION.cff` yet. Until it does:

- cite a **commit**, not a branch, because the code changes quickly;
- name the exact theorem (for example
  `Rewriting.CompressedRawCertifiedLocallyDecreasing.confluent_of_selfContainedCheck_eq_true`)
  and its [status label](README.md#status-vocabulary);
- for an executable result, give the command, the artifact path, and the
  trust base listed in [decreasing-diagrams.md](decreasing-diagrams.md#trust-base);
- cite the prior work the result depends on, as listed in
  [related work](decreasing-diagrams.md#related-work).

Template:

```bibtex
@software{metatheory_lean,
  author  = {Ramos, Arthur},
  title   = {Metatheory: Programming Language Foundations in {Lean} 4},
  url     = {https://github.com/Arthur742Ramos/Metatheory},
  version = {<commit SHA>},
  year    = {<year of that commit>},
  note    = {Lean 4 v4.24.0; MIT License}
}
```

The author name is taken from [`LICENSE`](../LICENSE). The drafts under
`paper/` and `artifacts/decreasing-diagrams/wpte-2026/` are anonymized
submissions. Do not cite them as published.

## Generated files: cleanup plan

This is a plan only. Nothing is moved or deleted in this PR.

Tracked files that are LaTeX build output rather than source:

| File | Why it is generated |
|---|---|
| `paper/itp2026-trs.aux` | pdfLaTeX auxiliary |
| `paper/itp2026-trs.log` | pdfLaTeX log (built 25 Jan 2026, TeX Live 2025) |
| `paper/itp2026-trs.out` | hyperref bookmarks |
| `paper/itp2026-trs.blg` | BibTeX log |
| `paper/itp2026-trs.bbl` | BibTeX output; some venues require it at submission, so keep a copy if needed |
| `paper/itp2026-trs.vtc` | LIPIcs volume table-of-contents entry |
| `paper/itp2026-trs.pdf` | compiled paper |

The intermediates are **stale**. `itp2026-trs.vtc` carries the title "A Lean 4
Toolbox for First-Order Term Rewriting: …", but `itp2026-trs.tex` now has
"Certified First-Order Term Rewriting in Lean 4: …". The PDF was probably built
from the older source as well. Not checked: there is no PDF text extractor in
the environment used for this pass.

Also worth reviewing, but not generated output:
`paper/trs-artifact.zip` (an older snapshot of the artifact; 93 files) and the
EPTCS template files in
`artifacts/decreasing-diagrams/wpte-2026/eptcs-style/` (`example.tex`,
`generic.bib`).

Suggested non-destructive sequence, each step its own small PR:

1. Add `paper/*.aux`, `*.log`, `*.out`, `*.blg`, `*.vtc` to `.gitignore`.
   `artifacts/decreasing-diagrams/wpte-2026/build/` is already ignored.
2. Rebuild the PDF from the current `.tex` and compare. Decide whether a PDF
   belongs in git at all, or in a release asset.
3. Only then `git rm --cached` the intermediates. History keeps them, and the
   working copy is untouched.
4. Decide whether `trs-artifact.zip` should become a release asset rather than
   a tracked binary.

No script, workflow or build file refers to any of these files; this was
checked with `grep` over `scripts/`, `.github/` and `build-draft.sh`.

## Not verified in this pass

- Building the LaTeX papers: no TeX installation was available.
- `scripts/prepare-wpte-2026.sh` and `scripts/check.ps1`.
- GitHub CI on this branch: this PR changes only Markdown. Whether CI's bare
  `lake build` compiles the library depends on `defaultTargets` (see
  [Build](#build)).
- The ~78 standalone modules, beyond the facts that they compile and contribute
  declarations.
