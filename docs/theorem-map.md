# Theorem and module map

This is a curated map of the core development, grouped by the question each
group answers. It is not a full index: the root module
[`Metatheory.lean`](../Metatheory.lean) imports 161 modules, and this page names
only the ones a researcher is likely to build on. Every fully qualified name
below was checked with `#check` against commit `70bae84`
(see [reproducibility](reproducibility.md#checking-this-map)).

Status labels are defined in the [index](README.md#status-vocabulary). Unless a
row says otherwise, the status is **Proved**, with axioms among `propext`,
`Quot.sound` and `Classical.choice`.

Generic rewriting lives in namespace `Rewriting`. The case studies live in
`Metatheory.<Dir>` (for example `Metatheory.Lambda`).

## Contents

- [Q1. When is an abstract relation confluent?](#q1-when-is-an-abstract-relation-confluent)
- [Q2. Can confluence be certified by finite checkable data?](#q2-can-confluence-be-certified-by-finite-checkable-data)
- [Q3. Are the standard calculi confluent?](#q3-are-the-standard-calculi-confluent)
- [Q4. Do well-typed terms normalize and keep their types?](#q4-do-well-typed-terms-normalize-and-keep-their-types)
- [Q5. Does first-order confluence reduce to critical pairs?](#q5-does-first-order-confluence-reduce-to-critical-pairs)
- [Q6. What else is known about System F?](#q6-what-else-is-known-about-system-f)
- [Outside the curated core](#outside-the-curated-core)
- [Parked modules](#parked-modules)

## Q1. When is an abstract relation confluent?

Directory: `Metatheory/Rewriting/`. Definitions are in
[`Basic.lean`](../Metatheory/Rewriting/Basic.lean): `Star`, `StarHead`,
`Plus`, `Joinable`, `Diamond`, `LocalConfluent`, `Confluent`, `SemiConfluent`,
`Terminating`. `Rewriting.Metatheory r` is an abbreviation for `Confluent r`
(the Church–Rosser property).

| Criterion | Lean name | File |
|---|---|---|
| Diamond ⇒ confluent | `Rewriting.confluent_of_diamond` | [`Diamond.lean`](../Metatheory/Rewriting/Diamond.lean) |
| Semi-confluent ⇒ confluent | `Rewriting.SemiConfluent.toConfluent` | [`Basic.lean`](../Metatheory/Rewriting/Basic.lean) |
| Newman: terminating + locally confluent ⇒ confluent | `Rewriting.confluent_of_terminating_localConfluent` | [`Newman.lean`](../Metatheory/Rewriting/Newman.lean) |
| Hindley–Rosen: union of confluent relations under a strong (single-step) commutation hypothesis | `Rewriting.confluent_union` | [`HindleyRosen.lean`](../Metatheory/Rewriting/HindleyRosen.lean) |
| Decreasing diagrams (symmetric strict form, see below) | `Rewriting.confluent_of_locallyDecreasing` | [`DecreasingDiagrams.lean`](../Metatheory/Rewriting/DecreasingDiagrams.lean) |
| Normal forms exist under termination | `Rewriting.hasNormalForm_of_terminating` | [`Basic.lean`](../Metatheory/Rewriting/Basic.lean) |
| Unique normal form under termination + confluence | `Rewriting.existsUnique_normalForm_of_terminating_confluent` | [`Basic.lean`](../Metatheory/Rewriting/Basic.lean) |

`confluent_of_locallyDecreasing` has this exact statement:

```lean
theorem Rewriting.confluent_of_locallyDecreasing
    {α : Sort u} {L : Type v} {r : LabeledARS α L} {lt : L → L → Prop}
    (wf : WellFounded lt) (hld : LocallyDecreasing r lt) :
    Confluent (LabeledUnion r)
```

`#print axioms` reports that it depends on no axioms. `LocallyDecreasing`
requires every local peak `b ←l₁ a →l₂ c` to close with steps whose labels are
below **both** `l₁` and `l₂`, on both sides. This is a strictly stronger
hypothesis than van Oostrom's condition. The consequences are discussed in
[decreasing-diagrams.md](decreasing-diagrams.md#what-is-formalized).

`CLAUDE.md` still calls this theorem future work. That note is out of date:
the theorem is proved.

## Q2. Can confluence be certified by finite checkable data?

Files: [`DecreasingDiagramsCertificate.lean`](../Metatheory/Rewriting/DecreasingDiagramsCertificate.lean),
[`DecreasingDiagramsExternal.lean`](../Metatheory/Rewriting/DecreasingDiagramsExternal.lean),
and the executable [`Ddcert.lean`](../Ddcert.lean). The full contract and trust
base are in [decreasing-diagrams.md](decreasing-diagrams.md).

| Result | Lean name | Status |
|---|---|---|
| Boolean checker is sound for a raw certificate, given a proof that its step list is complete | `Rewriting.RawCertifiedLocallyDecreasing.confluent_of_check_eq_true` | Proved |
| Same, for the canonical compressed format | `Rewriting.CompressedRawCertifiedLocallyDecreasing.confluent_of_check_eq_true` | Proved |
| Self-contained artifact: a successful check gives confluence of exactly the listed steps | `Rewriting.CompressedRawCertifiedLocallyDecreasing.confluent_of_selfContainedCheck_eq_true` | Proved |
| The checker accepts every certificate that satisfies `Valid` | `Rewriting.CompressedRawCertifiedLocallyDecreasing.check_eq_true_of_valid` | Proved |
| Finite support: step completeness obtained by enumeration | `Rewriting.RawCertifiedLocallyDecreasing.confluent_of_ofFinite_check_eq_true` | Proved |
| Non-terminating example that is confluent by certificate | `Metatheory.RewritingExample.step_confluent` | Proved |
| Typed family, confluent for every `n` | `Metatheory.RewritingFamily.step_confluent` | Proved |
| Committed JSON files match the generator and pass the check | `Metatheory.RewritingFamily.step5_confluent_via_file`, `Metatheory.RewritingExternalFamily.compressed5_confluent` | Proved (compiler-trusted) |
| `lake exe ddcert check-external <file>` | `Ddcert.checkExternal` | Executable |
| Artifact sizes and check times | `ddcert stats-*` | Experiment |

`check_eq_true_of_valid` is completeness **of the decision procedure with
respect to `Valid`**. It does not say that every confluent finite system has
an accepted certificate. That stronger statement is false for this criterion;
see [decreasing-diagrams.md](decreasing-diagrams.md#three-different-completeness-claims).

## Q3. Are the standard calculi confluent?

All five use parallel reduction plus a complete-development function (the
Takahashi method), then `Rewriting.confluent_of_diamond`.

| Calculus | Confluence | Diamond for `ParRed` | Directory |
|---|---|---|---|
| Untyped λ (de Bruijn, β) | `Metatheory.Lambda.confluence` | `Metatheory.Lambda.parRed_diamond` | [`Lambda/`](../Metatheory/Lambda/) |
| Combinatory logic (S, K) | `Metatheory.CL.confluent` | `Metatheory.CL.parRed_diamond` | [`CL/`](../Metatheory/CL/) |
| STLC + products, sums, unit | `Metatheory.STLCext.confluence` | `Metatheory.STLCext.parRed_diamond` | [`STLCext/`](../Metatheory/STLCext/) |
| STLC + booleans | `Metatheory.STLCextBool.confluence` | `Metatheory.STLCextBool.parRed_diamond` | [`STLCextBool/`](../Metatheory/STLCextBool/) |
| System F (strong reduction) | `Metatheory.SystemF.confluence` | `Metatheory.SystemF.parRed_diamond` | [`SystemF/`](../Metatheory/SystemF/) |

Related results:

- `Metatheory.Lambda.cbv_confluent` proves that call-by-value is confluent,
  via determinism (`Metatheory.Lambda.cbv_deterministic`).
- [`Lambda/Eta.lean`](../Metatheory/Lambda/Eta.lean) defines η and βη steps
  with basic lemmas. βη-confluence is **not** proved.
- Newman-style examples: `Metatheory.TRS.confluent` (a small arithmetic TRS)
  and `Metatheory.StringRewriting.confluent`.
- `Metatheory.TRS.confluence_equiv` proves one toy system confluent by both
  the diamond route and the Newman route.

## Q4. Do well-typed terms normalize and keep their types?

| System | Subject reduction | Strong normalization | Method |
|---|---|---|---|
| STLC | `Metatheory.STLC.subject_reduction` | `Metatheory.STLC.strong_normalization` | Tait reducibility; `Metatheory.STLC.fundamental_lemma` |
| STLC + products/sums | `Metatheory.STLCext.subject_reduction` | `Metatheory.STLCext.strong_normalization` | Reducibility |
| STLC + booleans | `Metatheory.STLCextBool.subject_reduction` | `Metatheory.STLCextBool.strong_normalization` | Erasure into `STLCext` (`Metatheory.STLCextBool.erase_typing`) |
| System F | `Metatheory.SystemF.subject_reduction` | `Metatheory.SystemF.strong_normalization` | Girard reducibility candidates |

The statements are for open terms in a typing context, for example:

```lean
theorem Metatheory.STLC.strong_normalization :
    HasType Γ M A → SN M
theorem Metatheory.SystemF.strong_normalization :
    HasType 0 Γ M τ → SN M          -- 0 free type variables
```

`Metatheory.STLCextBool.strong_normalization` concludes `STLCext.SN (erase M)`,
that is, normalization of the erased term, not of `M` itself.

## Q5. Does first-order confluence reduce to critical pairs?

Directory: [`TRS/FirstOrder/`](../Metatheory/TRS/FirstOrder/). Eight modules
are live: `Syntax`, `Positions`, `Rules`, `Unification`, `UnificationComplete`,
`CriticalPairs`, `Confluence`, `Completion`.

| Result | Lean name |
|---|---|
| Critical pair lemma | `Metatheory.TRS.FirstOrder.localConfluent_of_criticalPairsJoinable` |
| Knuth–Bendix: terminating + joinable critical pairs ⇒ confluent (needs non-variable left-hand sides) | `Metatheory.TRS.FirstOrder.confluent_of_terminating_criticalPairsJoinable` |
| Termination from a reduction ordering | `Metatheory.TRS.FirstOrder.terminating_of_ordering` |
| Soundness of fuel-bounded completion at a fixpoint | `Metatheory.TRS.FirstOrder.completionWithFuel_confluent_of_orientable` |
| Unification failure cases (occurs check, clash) | `Metatheory.TRS.FirstOrder.no_unifier_occurs`, `Metatheory.TRS.FirstOrder.no_unifier_clash` |

The Knuth–Bendix theorem takes a `NonVarLHS rules` hypothesis. The
[`paper/README.md`](../paper/README.md) statement leaves it out, and its line
numbers no longer match the source.

The weight, matrix and LPO orderings, dependency pairs and the worked examples
are **parked**: see [below](#parked-modules).

## Q6. What else is known about System F?

| Result | Lean name | File |
|---|---|---|
| Standardization | `Metatheory.SystemF.standardization` | [`Standardization.lean`](../Metatheory/SystemF/Standardization.lean) |
| Decidable type checking (sound and complete) | `Metatheory.SystemF.typeCheck_sound`, `Metatheory.SystemF.typeCheck_complete` | [`Decidability.lean`](../Metatheory/SystemF/Decidability.lean) |
| Abstraction theorem (binary, Reynolds-style) | `Metatheory.SystemF.abstraction` | [`Parametricity.lean`](../Metatheory/SystemF/Parametricity.lean) |
| Free theorem: `∀α. α → α` behaves as identity | `Metatheory.SystemF.free_theorem_forall_a_a_to_a_only_identity` | same |
| Church encodings | — | [`ChurchEncodings.lean`](../Metatheory/SystemF/ChurchEncodings.lean) (uses `native_decide`) |

## Outside the curated core

About 78 top-level files (`Metatheory/*.lean`: effects, session types,
abstract interpretation, game semantics, and so on) are standalone. They import
little or nothing from the core and usually define their own small
`Step`/`Path` kernel ([architecture](ARCHITECTURE.md#5-computational-paths-pattern-in-standalone-modules)).
They build and contain no `sorry`. They are not reviewed here, and their
statements are typically about small encodings rather than the textbook
theorem the file name suggests. Read a file's statements before citing it.
`Metatheory.Metrics` and `Metatheory.Basic` contain essentially no
declarations.

## Parked modules

The following modules are imported by `Metatheory.lean`, but their bodies sit
inside a `/- TODO: Fix Mathlib dependency … -/` block comment. They compile to
**zero** declarations (checked by counting each module's constants in the
compiled environment):

```text
Metatheory.TRS.FirstOrder.Ordering         Metatheory.TRS.FirstOrder.LPO
Metatheory.TRS.FirstOrder.DependencyPairs  Metatheory.TRS.FirstOrder.CaseStudy
Metatheory.TRS.FirstOrder.BooleanCaseStudy Metatheory.TRS.FirstOrder.GroupTheory
Metatheory.TRS.FirstOrder.Examples
```

The root README's "First-Order TRS (Completion + Orderings)" section and the
ITP paper's module table both describe content from these modules. Treat that
content as unavailable until the modules are restored.
