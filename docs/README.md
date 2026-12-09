# Metatheory documentation

This is the entry point for people doing research with this repository. It
covers what is proved, what is only executed or measured, and what is still
open. The root [README](../README.md) is the project overview; this directory
goes into more detail and is more careful about claims.

## First run (about 5 minutes)

Toolchain: Lean `v4.24.0` (pinned in [`lean-toolchain`](../lean-toolchain)),
installed through [elan](https://github.com/leanprover/elan). There are no Lake
package dependencies (no Mathlib): [`lake-manifest.json`](../lake-manifest.json)
lists none.

```bash
git clone https://github.com/Arthur742Ramos/Metatheory.git
cd Metatheory
lake build Metatheory ddcert        # explicit targets; see the note below
lake exe ddcert check-external artifacts/decreasing-diagrams/external/fan3.json
lake exe ddcert check-external artifacts/decreasing-diagrams/negative/fan3-missing-peak.json   # expected: rejected, exit 1
```

> **Name the build targets.** These docs always write
> `lake build Metatheory ddcert`. Naming the targets builds the library and the
> checker whether or not the `lakefile.toml` you have checked out declares
> `defaultTargets`. What a bare `lake build` builds depends on that field, so
> these docs make no claim about it. See [reproducibility](reproducibility.md#build).

On a 4-core container, a clean `lake build Metatheory ddcert` built 176 jobs in
about 45 s of wall-clock time (toolchain download not counted).

## Where to go next

| If you want to… | Read |
|---|---|
| know which theorems exist and where | [Theorem and module map](theorem-map.md) |
| use or extend the decreasing-diagram certificates and `ddcert` | [Decreasing diagrams and the certificate checker](decreasing-diagrams.md) |
| rebuild, re-check artifacts, audit axioms, or cite the work | [Reproducibility and citation](reproducibility.md) |
| pick up an open problem | [Research agenda](research-agenda.md) |
| learn the proof techniques (parallel reduction, Newman, Tait) | [Proof techniques](proof-techniques.md) |
| write your first Lean file against the library | [Getting started](getting-started.md) |
| see how directories depend on each other | [Architecture](ARCHITECTURE.md) |

## Status vocabulary

These docs label every claim with one of the following:

| Label | Meaning |
|---|---|
| **Proved** | A Lean theorem checked by the kernel. `#print axioms` shows only `propext`, `Quot.sound`, and possibly `Classical.choice`. |
| **Proved (compiler-trusted)** | A Lean theorem whose proof uses `native_decide`. Under Lean 4.24.0, `#print axioms` then also lists `Lean.ofReduceBool` and `Lean.trustCompiler` ([exact output](reproducibility.md#sorry-and-axiom-audit)). |
| **Executable** | The answer comes from running compiled code (`lake exe ddcert …`). The algorithm's soundness is proved, but no proof term is produced for this particular run. |
| **Experiment** | Measured sizes and timings. Timings depend on the machine; sizes are deterministic. |
| **Open** | Not established in this repository. Labelled as a question, never as a result. |
| **Parked** | The module is imported but its whole body is commented out, so it compiles to no declarations. |

## Layout of this directory

```text
docs/
├── README.md               ← you are here (index + first run)
├── theorem-map.md          ← curated theorems, grouped by research question
├── decreasing-diagrams.md  ← formal criterion, checker contract, trust base, related work
├── reproducibility.md      ← build/verify commands, axiom audit, citation, cleanup plan
├── research-agenda.md      ← focused open questions with success/failure criteria
├── proof-techniques.md     ← tutorial on the main proof methods
├── getting-started.md      ← first Lean file using the library
└── ARCHITECTURE.md         ← directory dependency graph and design decisions
```
