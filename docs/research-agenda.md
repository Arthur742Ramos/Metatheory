# Research agenda

This is a short list of open questions that the current code can support. Each
item states what is known, what would count as progress, and what would count
as failure. None of these are results. Maintenance work (fixing the build
targets, restoring parked modules) is listed separately at the
[end](#maintenance-items-not-research).

Status labels follow the [index](README.md#status-vocabulary).

## A1. Close the gap to van Oostrom's criterion

**Known.** The formalized `LocallyDecreasing` is the symmetric strict variant
([details](decreasing-diagrams.md#what-is-formalized)). It is incomplete even
for finite confluent systems. Zankl's Isabelle formalization (RTA 2013) already
covers the general valley and conversion versions.

**Question.** Formalize the valley version with facing steps in Lean, as
`LocallyDecreasingVO` or similar. Then:

1. prove `LocallyDecreasing r lt → LocallyDecreasingVO r lt`;
2. prove `confluent_of_locallyDecreasingVO`;
3. extend the certificate format and checker so that a valley may contain one
   facing step per side;
4. add the counterexample below to the library, and a positive artifact for
   the same system that the extended checker accepts.

**Success.** All four hold, with `#print axioms` showing no new axioms, and the
existing 7 + 101 positive artifacts are still accepted unchanged (possibly
through a format version field).

**Failure.** The extended checker accepts any of the 10 existing negative
artifacts, or the soundness proof needs an axiom beyond `propext`,
`Quot.sound` and `Classical.choice`.

This is a reproduction of known mathematics in a new system. Describe it that
way.

Proof of the counterexample (checked against commit `70bae84` with
`lake env lean`; `#print axioms` reports that `not_locallyDecreasing` and
`base_confluent` depend on no axioms; not yet in the library). The argument in
`key`: every label `lc` of the edge `a → c` yields, from the peak
`b ← a →lc c`, a label of the same edge that is strictly below `lc`. That
contradicts well-foundedness. With several labels per edge the smaller label
need not be `lc` itself.

```lean
import Metatheory
open Rewriting

namespace Counter

inductive N | a | b | c deriving DecidableEq

/-- a → b, b → a, a → c : confluent, normal form c. -/
inductive Base : N → N → Prop
  | ab : Base .a .b
  | ba : Base .b .a
  | ac : Base .a .c

theorem base_confluent : Confluent Base := by
  have hc : ∀ x, Star Base x .c := by
    intro x
    cases x with
    | a => exact Star.single .ac
    | b => exact Star.head .ba (Star.single .ac)
    | c => exact Star.refl _
  intro x y z _ _
  exact ⟨.c, hc y, hc z⟩

/-- No labeling of `Base`, under any well-founded order, is `LocallyDecreasing`. -/
theorem not_locallyDecreasing {L : Type} (r : LabeledARS N L) (lt : L → L → Prop)
    (wf : WellFounded lt) (hr : ∀ x y, (∃ l, r l x y) ↔ Base x y) :
    ¬ LocallyDecreasing r lt := by
  intro hld
  have hc : ∀ l y, ¬ r l .c y := by
    intro l y h; have := (hr .c y).1 ⟨l, h⟩; cases this
  have into_c : ∀ l x, r l x .c → x = .a := by
    intro l x h; have := (hr x .c).1 ⟨l, h⟩; cases this; rfl
  obtain ⟨lb, hlb⟩ := (hr .a .b).2 .ab
  obtain ⟨l0, hl0⟩ := (hr .a .c).2 .ac
  have stay : ∀ {P} {y}, StarPred r P .c y → y = .c := by
    intro P y h
    induction h with
    | refl => rfl
    | tail _ l _ hstep ih => subst ih; exact absurd hstep (hc _ _)
  have last : ∀ {P} {x y}, StarPred r P x y → y = .c → x ≠ .c → ∃ l, P l ∧ r l .a .c := by
    intro P x y h
    induction h with
    | refl => intro h1 h2; exact absurd h1 h2
    | tail _ l hl hstep _ =>
      intro hy _; subst hy
      have := into_c _ _ hstep; subst this
      exact ⟨l, hl, hstep⟩
  have key : ∀ lc, r lc .a .c → False := by
    intro lc
    refine WellFounded.induction (C := fun l => r l .a .c → False) wf lc ?_
    intro lc ih hlc
    obtain ⟨d, hbd, hcd⟩ := hld .a .b .c lb lc hlb hlc
    have hd := stay hcd; subst hd
    obtain ⟨l, ⟨_, hl2⟩, hstep⟩ := last hbd rfl (by decide)
    exact ih l hl2 hstep
  exact key l0 hl0

end Counter
```

## A2. Compact symbolic certificates for finitely presented systems

**Known.** A self-contained artifact lists every step of a finite relation, so
its size is at least linear in the number of steps. That is a lower bound only.
The full certificate also contains a certificate per peak with its valley
paths, and the format does not bound the length of those paths, so the step
count gives no upper bound on the total size. On the
generated external family the measured sizes are (exact, deterministic; from
`lake exe ddcert stats-external-family-range 100`):

| n | steps | raw certs | compressed certs | raw JSON bytes | compressed JSON bytes | compressed bytes / step |
|---|---|---|---|---|---|---|
| 0 | 5 | 7 | 1 | 1,065 | 323 | 64.6 |
| 10 | 55 | 77 | 11 | 11,995 | 3,532 | 64.2 |
| 50 | 255 | 357 | 51 | 57,357 | 17,000 | 66.7 |
| 100 | 505 | 707 | 101 | 115,757 | 34,500 | 68.3 |

On this family, compression removes about 70% of the JSON bytes and about 85%
of the certificates. Both sizes grow roughly linearly in `n`; bytes per step
creep up slowly because the decimal numerals get longer. These numbers describe
this one family, not certificates in general.

For a relation with infinitely many steps, the self-contained mode cannot be
used at all, and `StepsComplete` becomes a proof obligation outside the
checker. Prior art already handles some finitely
presented systems: CeTA checks rule-labeling certificates for left-linear TRSs
(Nagele and Zankl, RTA 2015; LMCS 2017), and those TRSs are finite
presentations of usually infinite ARSs. In Lean, the typed family
`Metatheory.RewritingFamily.step_confluent` is proved for every `n` by a uniform
hand-written argument. That is a proof, not an exchangeable certificate.

**Question.** Is there a certificate language `C`, with a semantics
`⟦·⟧ : C → LabeledARS α Nat` given by a finite presentation (a parameterized
family, or finitely many rule schemas), and a Lean-verified checker, such that

```lean
theorem confluent_of_symbolicCheck (c : C) :
    symbolicCheck c = true → Confluent (LabeledUnion ⟦c⟧)
```

holds and certificates stay small where explicit ones grow?

**Baseline (exact).** The generated external family
`Metatheory.RewritingExternalFamily` at parameter `n`. Measure it with the
existing harness:

```bash
lake exe ddcert stats-external-family-range 100   # CSV: n, steps, …, compressed_json_bytes, …
```

At `n = 100` the baseline is 505 steps, 101 compressed certificates and
34,500 compressed JSON bytes. A rerun reproduced every non-timing column of the
committed CSV exactly. The compressed check time at `n = 100` is 18,603 µs in
the committed CSV; reruns on 4-core containers measured 15,599 µs and
11,592 µs.

**Success criteria** (all of them):

1. The soundness theorem above, with `#print axioms` showing no axioms beyond
   `propext`, `Quot.sound` and `Classical.choice`.
2. An adequacy theorem tying the new format to the old one on the baseline:
   for every `n`, `⟦familyCert n⟧ = (RewritingExternalFamily.compressed n).embeddedRelation`
   (or the corresponding equivalence of relations).
3. Certificate size O(log n) for the baseline family, that is, constant apart
   from the numeral `n`. Check time measured up to `n = 1000` with the same
   harness, and growing sublinearly in `5n + 5`.
4. A second family, specified independently, checked by the same checker
   without changing it. The internal `RewritingFamily` is a candidate.
5. At least one system with infinitely many steps that the checker certifies,
   and that the explicit format cannot express.

**Failure criteria** (any one ends the attempt in its current form):

- the checker only works for the one family it was designed around (criterion 4
  fails);
- size or check time is Ω(n) on the baseline, so it is no better asymptotically
  than compressed explicit certificates;
- soundness needs a new axiom, or a component that is not verified in Lean;
- a symbolic version of any of the 10 negative artifacts is accepted;
- no meaningful difference from CeTA's rule-labeling certificates can be stated
  for the class of systems handled.

This is a research question. Nothing here claims that such certificates exist
or that this repository would be first to build them.

## A3. Reduce what the checker trusts

**Known.** `ddcert` runs compiled code. Under Lean 4.24.0, `#print axioms`
for the two file-backed theorems (`compressed5_confluent`,
`step5_confluent_via_file`) lists `Lean.ofReduceBool` and `Lean.trustCompiler`,
which come from `native_decide`
([exact output](reproducibility.md#sorry-and-axiom-audit),
[trust base](decreasing-diagrams.md#trust-base)).

**Question.** Up to what artifact size can kernel evaluation (`decide`) replace
`native_decide` in the file-backed theorems, and at what elaboration cost?

**Success.** A measured curve: artifact size against kernel-check time, for
the external family from `n = 0` upwards, together with the size at which
kernel checking stops being practical.

**Failure.** Not applicable. This is a measurement, and a negative curve is
still useful.

## A4. Interoperability with CPF/CeTA

**Question.** Can the explicit finite certificates be translated to and from
CPF, so that the same artifact is checked by both CeTA and `ddcert`?

**Success.** A translator, plus agreement on all 7 + 101 positive and 10
negative artifacts.

Agreement between independent checkers is evidence of correctness. It is not
a novelty claim. If benchmarks are listed in an external collection (for
example the Confluence Problems database used by CoCo), report that as
external use.

## Maintenance items (not research)

These block or distort the items above, but none of them is a research
question.

- The CI workflows, `scripts/check.sh` and the root README use bare
  `lake build`. They compile the library only if `lakefile.toml` declares
  `defaultTargets` that include it. Setting that field
  (`defaultTargets = ["Metatheory", "ddcert"]`) or naming targets in CI belongs
  in a build PR, not here. These docs name the targets explicitly, so they hold
  either way.
- Seven `TRS/FirstOrder` modules are parked
  ([list](theorem-map.md#parked-modules)). Either restore them or stop
  describing them as available in the README and in `paper/README.md`.
- The docstring of `DecreasingDiagrams.lean` states a completeness result that
  does not apply to the definition in that file. `CLAUDE.md` still calls the
  theorem future work.
- Generated LaTeX intermediates are tracked in git; see the
  [cleanup plan](reproducibility.md#generated-files-cleanup-plan).
