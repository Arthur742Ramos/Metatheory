# Architecture

This page describes how the code is organized and how its parts depend on
each other. For *what is proved*, see the [theorem map](theorem-map.md).
Facts here were checked against commit `70bae84`.

## 1. Two tiers

### A. Core development (`Metatheory/<Dir>/`)

| Directory | Role |
|---|---|
| `Rewriting/` | Generic abstract rewriting: closures, confluence criteria, decreasing diagrams, certificates |
| `Lambda/`, `CL/` | Untyped λ-calculus and combinatory logic (Church–Rosser) |
| `TRS/`, `StringRewriting/` | Small terminating systems (Newman); `TRS/FirstOrder/` holds first-order TRS theory |
| `STLC/`, `STLCext/`, `STLCextBool/` | Simply typed calculi: subject reduction, strong normalization, confluence |
| `SystemF/` | Polymorphic λ-calculus: subject reduction, SN, confluence, standardization, parametricity, decidable typing |

The core directories share `Rewriting` (`Star`, `Confluent`, `Diamond`,
`Terminating`, normal forms). Generic theorems are proved once and applied in
each case study. [`Rewriting/Compat.lean`](../Metatheory/Rewriting/Compat.lean)
provides Mathlib-style *names* (`ReflTransGen`, `IsConfluent`, …) as aliases.
The project does **not** depend on Mathlib; its Lake manifest lists no
packages.

### B. Standalone modules (`Metatheory/*.lean`)

There are 78 top-level files covering effects, macros, abstract
interpretation, domain/game/category semantics, compilation, and advanced type
disciplines. 76 of them import nothing. The exceptions are
`Metatheory/SessionProc.lean`, which imports `SessionTypes`, and
`Metatheory/Metrics.lean`, which imports core modules but declares nothing.
Most of these files define a small local `Step`/`Path` kernel instead of using
`Rewriting` (see [§5](#5-computational-paths-pattern-in-standalone-modules)).

### C. Executable and artifacts

| Path | Role |
|---|---|
| [`Ddcert.lean`](../Ddcert.lean) | `lean_exe ddcert`: export, check and measure decreasing-diagram certificates |
| [`artifacts/decreasing-diagrams/`](../artifacts/decreasing-diagrams/) | committed JSON certificates and CSV measurements |
| [`scripts/`](../scripts/) | `check.sh` / `check.ps1` (build + placeholder scan), artifact regeneration, WPTE bundle |
| `Main.lean` | prints a banner; it is **not** a Lake target |

## 2. Core dependency graph

These are the directory-level imports, computed from the `import` lines:

```text
Rewriting       -> (none)
Lambda          -> Rewriting
CL              -> Rewriting
TRS             -> Rewriting
StringRewriting -> Rewriting
STLC            -> Lambda, Rewriting
STLCext         -> Rewriting
STLCextBool     -> STLCext, Rewriting
SystemF         -> Rewriting
```

```mermaid
graph TD
  Rewriting --> Lambda
  Rewriting --> CL
  Rewriting --> TRS
  Rewriting --> StringRewriting
  Rewriting --> STLC
  Rewriting --> STLCext
  Rewriting --> STLCextBool
  Rewriting --> SystemF
  Lambda --> STLC
  STLCext --> STLCextBool
```

Pipelines inside directories:

- **Lambda:** `Term → Beta → MultiStep → Parallel → Complete → Diamond → Confluence / Generic`
- **STLCext:** `Types/Terms/Reduction → Parallel/Complete → Confluence`; `Typing → Normalization`
- **SystemF:** `Types/Terms/Typing → SubjectReduction, StrongReduction, StrongNormalization → Parallel/Complete/Diamond → Confluence`; `Standardization`, `Parametricity`, `Decidability` on top
- **TRS, StringRewriting:** `Syntax/Rules → termination + local confluence → Newman`
- **TRS/FirstOrder:** `Syntax → Positions → Rules → Unification(Complete) → CriticalPairs → Confluence → Completion`
- **Decreasing diagrams:** `DecreasingDiagrams → DecreasingDiagramsCertificate → DecreasingDiagramsExternal → {ExternalBenchmarks, ExternalFamily}`; `DecreasingDiagramsExample` and `DecreasingDiagramsFamily` build on `Certificate`; `Ddcert.lean` imports all of them

## 3. Core types and relations

| Name | Location | Role |
|---|---|---|
| `Term` | `Lambda/Term.lean`, `CL/Syntax.lean`, `SystemF/Terms.lean`, `STLCext*/Terms.lean`, `TRS/FirstOrder/Syntax.lean` | Object-language terms (de Bruijn for λ and System F; first-order terms over a `Signature` in TRS) |
| `Ty` | `STLC/Types.lean`, `STLCext/Types.lean`, `STLCextBool/Types.lean`, `SystemF/Types.lean` | Type grammars |
| `Subst` | `TRS/FirstOrder/Syntax.lean` (`Nat → Term sig`), `SystemF/` | Substitutions |
| `Signature`, `Rule`, `RuleSet` | `TRS/FirstOrder/Syntax.lean`, `Rules.lean` | First-order signatures and rules |
| `HasType` | `STLC/Typing.lean`, `STLCext/Typing.lean`, `STLCextBool/Typing.lean`, `SystemF/Typing.lean` | Typing judgments |
| `ParRed` | `Lambda/`, `CL/`, `STLCext/`, `STLCextBool/`, `SystemF/` `Parallel.lean` | Parallel reduction |
| `Star`, `StarHead`, `Plus`, `Joinable`, `Diamond`, `Confluent`, `SemiConfluent`, `Terminating` | `Rewriting/Basic.lean` | Generic closures and properties |
| `LabeledARS`, `StarPred`, `LocallyDecreasing` | `Rewriting/DecreasingDiagrams.lean` | Labeled systems |
| `StepTriple`, `RawPeakCertificate`, `RawCertifiedLocallyDecreasing`, `CompressedRawCertifiedLocallyDecreasing` | `Rewriting/DecreasingDiagramsCertificate.lean` | Certificate data |

## 4. Key theorems

The curated list, grouped by question and with exact names, is in the
[theorem map](theorem-map.md).

## 5. Computational paths pattern in standalone modules

Many standalone modules repeat a lightweight kernel:

```lean
inductive Step (α : Type) : α → α → Type
inductive Path (α : Type) : α → α → Type
def Path.trans : Path α a b → Path α b c → Path α a c
def Path.symm : Path α a b → Path α b a
def Path.congrArg ...
```

- `Step`: named atomic rewrite or equational moves.
- `Path`: an explicit proof object for a chain of steps.
- `trans` composes chains; `symm` reverses them; `congrArg` and its variants
  lift a path through a context.

This gives each file a small domain-specific equational framework, without the
generic ARS stack. It also means results in these files are about their own
local `Step` relation, and do not connect to the core theorems.

## 6. Design decisions

**De Bruijn indices** (`Lambda`, the STLC family, `SystemF`). These avoid
α-conversion and give structural recursion for shifting and substitution.
The substitution lemmas (`shift_shift_comm`, `subst_subst_gen`, …) are in
`Lambda/Term.lean`.

**Parallel reduction for confluence** (`Lambda`, `CL`, `STLCext`,
`STLCextBool`, `SystemF`). Each defines `ParRed` and a `complete` development,
proves the diamond property, and then applies `Rewriting.confluent_of_diamond`.

**Reducibility for strong normalization** (`STLC/Normalization.lean`,
`STLCext/Normalization.lean`, `SystemF/StrongNormalization.lean`). Each
defines a reducibility predicate, proves the CR properties and a fundamental
lemma, and derives SN. `STLCextBool` instead obtains SN by erasure into
`STLCext`.

**Certificates are data, soundness is a theorem**
(`DecreasingDiagramsCertificate.lean`). Certificates are proof-free
structures with a boolean checker and a proof that the checker is sound.
Completeness of the step list is a separate hypothesis, because it cannot be
decided for infinite relations. See
[decreasing-diagrams.md](decreasing-diagrams.md#the-certificate-layer).

## 7. Parked code

Seven `TRS/FirstOrder` modules (orderings, LPO, dependency pairs, case studies,
examples) compile to no declarations. Their bodies are commented out behind
`TODO: Fix Mathlib dependency` notes. The full list is in
[theorem-map.md](theorem-map.md#parked-modules).

`Metatheory/Metrics.lean` also declares nothing, for a different reason: it is
a list of `#check` commands, and its docstring is out of date (it still calls
decreasing diagrams "definitions only").
