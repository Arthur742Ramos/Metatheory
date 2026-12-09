# Decreasing diagrams and the certificate checker

This page covers three things: what the Lean development proves about
decreasing diagrams, what the `ddcert` executable checks and what it trusts,
and how this work relates to earlier work. It is the reference for anyone
writing about or extending the certificate layer.

## Contents

- [What is formalized](#what-is-formalized)
- [Three different completeness claims](#three-different-completeness-claims)
- [The certificate layer](#the-certificate-layer)
- [The `ddcert` executable](#the-ddcert-executable)
- [Trust base](#trust-base)
- [Artifacts and experiments](#artifacts-and-experiments)
- [Related work](#related-work)

## What is formalized

**Proved.** File: [`Metatheory/Rewriting/DecreasingDiagrams.lean`](../Metatheory/Rewriting/DecreasingDiagrams.lean).

```lean
abbrev LabeledARS (α : Sort u) (L : Type v) := L → α → α → Prop

def LocallyDecreasing (r : LabeledARS α L) (lt : L → L → Prop) : Prop :=
  ∀ a b c l₁ l₂, r l₁ a b → r l₂ a c →
    ∃ d, StarPred r (fun l => lt l l₁ ∧ lt l l₂) b d ∧
         StarPred r (fun l => lt l l₁ ∧ lt l l₂) c d

theorem confluent_of_locallyDecreasing
    (wf : WellFounded lt) (hld : LocallyDecreasing r lt) :
    Confluent (LabeledUnion r)
```

The proof goes through semi-confluence, by well-founded induction on the label
of the single step (`semiConfluent_of_locallyDecreasing`), and then applies
`SemiConfluent.toConfluent`. It uses no axioms.

**How this differs from van Oostrom's criterion.** In van Oostrom's valley
version (TCS 1994), a peak `b ←l₁ a →l₂ c` may close as

```text
b →*(< l₁)  · →=(l₂)  · →*(< l₁ or < l₂)  d
c →*(< l₂)  · →=(l₁)  · →*(< l₁ or < l₂)  d
```

Each side may use one *facing* step that carries the opposite peak label, and
labels after it only need to be below one of the two peak labels. The Lean
definition allows neither. Every closing step must be below **both** `l₁` and
`l₂`. So the Lean hypothesis is stronger, and the theorem is a special case of
van Oostrom's theorem.

This difference matters in practice. Take the three-element system
`a → b`, `b → a`, `a → c`. It is confluent, because every element reaches the
normal form `c`. Yet no labeling makes it `LocallyDecreasing` under any
well-founded order, even when one step carries several labels. Take any label
`l` of the edge `a → c`, and the peak `b ← a →l c`. Since `c` is a normal form,
the peak must close at `c`, and the only step into `c` is `a → c`. So the path
from `b` ends with `a → c` under some label `l'` that must be below `l`. Thus
every label of `a → c` forces a strictly smaller label of the same edge, which
gives an infinite descending chain and contradicts well-foundedness. If each
edge has a single label, `l'` is `l` itself and the contradiction is immediate.
With several labels per edge, `l'` may be a different label of `a → c`. The Lean
proof is a well-founded induction over the labels of `a → c`. With van Oostrom's
condition, the labeling `a→b : 1`, `b→a : 0`, `a→c : 1` works, using `a → c` as
the facing step.

This counterexample was machine-checked in a scratch file against this
repository (no axioms) while writing this page. It is **not** in the library
yet; the proof script is in [research agenda, item A1](research-agenda.md#a1-close-the-gap-to-van-oostroms-criterion).

The module docstring of `DecreasingDiagrams.lean` says "the decreasing
diagrams technique is complete for countable systems". That is true of van
Oostrom's notion. It is **not** true of the `LocallyDecreasing` defined in that
file, as the example above shows.

## Three different completeness claims

These three claims are easy to confuse. Keep them apart in writing:

1. **Existential completeness of the method.** For the *original* criterion,
   every confluent countable ARS has some labeling that makes it decreasing
   (van Oostrom 1994). Endrullis, Klop and Overbeek (FSCD 2018) show that two
   labels suffice. Endrullis, Ivanov and van Raamsdonk (arXiv:2610.06368,
   October 2026, preprint) state in their abstract that every confluent system,
   with no countability restriction, has a locally decreasing labeling with
   three labels, that two labels do not suffice in general, and that the proof
   is machine-checked in Isabelle/HOL and Lean. This is mathematics from the
   literature. The repository does not formalize it.
2. **Completeness of the formalized criterion.** For the symmetric strict
   `LocallyDecreasing` in this repository, existential completeness **fails**,
   even for finite systems (the example above).
3. **Completeness of the checker.** `check_eq_true_of_valid` (raw and
   compressed) proves that the boolean checker returns `true` on every
   certificate that satisfies `Valid`. This says the decision procedure decides
   its own specification. It says nothing about whether a certificate exists.
   The compressed checker used by `ddcert check-external` also requires
   canonical form (`StrictValid`), so a valid certificate is accepted only
   after canonicalization (`strictCheck_eq_true_of_ofRaw_valid`).

The checker is sound for confluence. It does not search for certificates, and
it is incomplete with respect to confluence: by (2), some finite confluent
systems have no certificate it could ever accept.

## The certificate layer

**Proved.** File: [`DecreasingDiagramsCertificate.lean`](../Metatheory/Rewriting/DecreasingDiagramsCertificate.lean).

| Object | Meaning |
|---|---|
| `StepTriple α L` | one labeled step `(label, source, target)` |
| `RawPeakCertificate` | a local peak (two steps with the same source) and an explicit valley: join point, left path, right path |
| `RawCertifiedLocallyDecreasing` | `steps : List StepTriple` and `certs : List RawPeakCertificate` |
| `CompressedRawCertifiedLocallyDecreasing` | the same, but keeping only one certificate per unordered non-trivial peak, in canonical order |

A raw package is `Valid r lt` when:

- `StepsSound`: every listed step is a real step of `r`;
- `CoversAllPeaks`: every pair of listed steps with the same source has a
  certificate. Its valley paths must consist of real steps of `r`, and every
  label on them must be below both peak labels.

`Valid` alone does not give `LocallyDecreasing r lt`. You also need
`StepsComplete r`: every real step of `r` appears in the list. For a relation
on an infinite carrier this cannot be decided, so it is a separate proof
obligation. There are two ways to discharge it:

- `ofFinite`: enumerate the steps from a `FiniteLabeledARS` support with
  decidable `r`; then `stepsComplete_ofFinite` holds by construction.
- Self-contained mode ([`DecreasingDiagramsExternal.lean`](../Metatheory/Rewriting/DecreasingDiagramsExternal.lean)):
  *define* the relation to be exactly the listed steps (`embeddedRelation`).
  Then soundness and completeness of the list hold trivially:

```lean
theorem CompressedRawCertifiedLocallyDecreasing.confluent_of_selfContainedCheck_eq_true
    [DecidableEq α] [DecidableEq L] [DecidableRel lt]
    (wf : WellFounded lt) {raw : CompressedRawCertifiedLocallyDecreasing α L}
    (hcheck : raw.selfContainedCheck (lt := lt) = true) :
    Confluent (LabeledUnion raw.embeddedRelation)
```

What this theorem guarantees is confluence of **the relation consisting
exactly of the steps in the file**. If a producer exported a fragment of a
larger system (a TRS, for example), the theorem says nothing about that larger
system. Showing that the list is complete for an intended system is outside
the checker.

## The `ddcert` executable

**Executable.** Source: [`Ddcert.lean`](../Ddcert.lean). Target: `lean_exe ddcert`
in [`lakefile.toml`](../lakefile.toml).

| Command | Checks | Relation and order |
|---|---|---|
| `check-external <file.json>` | compressed, canonical, self-contained | `embeddedRelation`, `α = L = Nat`, `lt = (· < ·)` |
| `check-external-raw <file.raw.json>` | raw, self-contained | same |
| `check-example <file.json>` | compressed, against the fixed Lean relation `RewritingExample.LStep` | `Nat` labels, `<` |
| `check-family <n> <file.json>` | compressed, against `RewritingFamily.LStep n` | `RewritingFamily.LabelLt n` |

The process exits with `0` and prints `ok: …` when the certificate is accepted,
and exits with `1` when it is rejected or fails to parse. Run `lake exe ddcert`
with no arguments to list all 24 subcommands (it exits with `1`). The export, stats and roundtrip
subcommands generate or measure artifacts; they check nothing new.

JSON shape (compressed `external/fan3.json`, abbreviated):

```json
{"steps":[{"label":3,"source":0,"target":1}, …, {"label":0,"source":4,"target":0}],
 "certs":[{"source":0,"leftLabel":3,"leftTarget":1,"rightLabel":3,"rightTarget":2,
           "valley":{"join":4,"leftPath":[[2,4]],"rightPath":[[2,4]]}}, …]}
```

Each path entry is `[label, target]`.

## Trust base

When `ddcert check-external f.json` prints `ok`, you are relying on:

1. the Lean kernel, for the proof of `confluent_of_selfContainedCheck_eq_true`
   (axioms `propext`, `Quot.sound`);
2. the Lean compiler and runtime, which evaluate `selfContainedCheck` as native
   code. No proof term is produced for the specific file;
3. `Lean.Json` parsing and the derived `FromJson` instances. These are
   unverified. A parser bug cannot make a false confluence claim about the
   parsed object, but it could make the parsed object differ from what the
   file appears to say;
4. the semantics above: confluence of the listed steps under `Nat.lt`, and
   nothing more.

Theorems such as `RewritingExternalFamily.compressed5_confluent` and
`RewritingFamily.step5_confluent_via_file` bring a committed JSON file into a
Lean proof with `include_str` and `native_decide`. They are **Proved
(compiler-trusted)**. Under Lean 4.24.0, `#print axioms` gives exactly
`[propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]` for
`compressed5_confluent` and
`[propext, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]`
for `step5_confluent_via_file`
([full output](reproducibility.md#sorry-and-axiom-audit)). By contrast,
`RewritingFamily.step_confluent` (for every `n`, with no file involved) uses
only `propext` and `Quot.sound`. A `ddcert` run produces no theorem at all, so
there is no `#print axioms` output for it; its trust base is the list above.

## Artifacts and experiments

The directory is [`artifacts/decreasing-diagrams/`](../artifacts/decreasing-diagrams/);
see its [README](../artifacts/decreasing-diagrams/README.md) for the layout.

| Set | Count | Expected result |
|---|---|---|
| `external/*.json`, `*.raw.json` | 7 benchmarks × 2 formats | accept |
| `external-family/family-{0..100}.json`, `.raw.json` | 101 × 2 | accept |
| `negative/*.json` | 5 | reject (exit 1) |
| `external-family-negative/*.json` | 5 | reject (exit 1) |
| `example.json`, `family-{0..20}.json` | 22 | accept with `check-example` / `check-family` |

These were checked during this docs pass: all 7 external benchmarks in both
formats, `family-100`, `example.json` and `family-5.json` were accepted, and
all 10 negatives were rejected.

**Experiment.** In the generated external family, instance `n` has
`5n + 5` steps and `n + 1` compressed certificates (the raw and compressed
lengths are proved in `raw_steps_length` and `stats_steps`). Byte counts are
deterministic:

| n | steps | compressed certs | raw JSON bytes | compressed JSON bytes |
|---|---|---|---|---|
| 0 | 5 | 1 | 1,065 | 323 |
| 100 | 505 | 101 | 115,757 | 34,500 |

The committed CSV ([`wpte-2026/external-family-stats-100.csv`](../artifacts/decreasing-diagrams/wpte-2026/external-family-stats-100.csv))
records a compressed check time of 18,603 µs at `n = 100`. Reruns on 4-core
containers measured 15,599 µs and 11,592 µs. Treat the
timings as machine-dependent, and the sizes as exact.

On this family, compression removes about 70% of the JSON bytes, and both
formats still grow roughly linearly in `n` (compressed: 64.6 bytes per step at
`n = 0`, 68.3 at `n = 100`). In general an explicit artifact is at least linear
in the number of steps, because it lists them all. That is only a lower bound:
the total size also depends on the valley paths, whose length the format does
not bound.
The family's linear growth is the starting point for [agenda item A2](research-agenda.md#a2-compact-symbolic-certificates-for-finitely-presented-systems).

## Related work

Credit the following work explicitly, and do not describe this repository's
criterion or checker as new on points these works already cover.

- **van Oostrom (1994).** *Confluence by Decreasing Diagrams.* TCS 126(2),
  259–280. Origin of the method and of its completeness for countable systems.
  Its conversion version: van Oostrom, *Confluence by Decreasing Diagrams —
  Converted*, RTA 2008, LNCS 5117.
- **Zankl (2013).** *Confluence by Decreasing Diagrams — Formalized.* RTA 2013,
  LIPIcs 21, 352–367, [doi:10.4230/LIPIcs.RTA.2013.352](https://doi.org/10.4230/LIPIcs.RTA.2013.352);
  AFP entry [Decreasing-Diagrams](https://www.isa-afp.org/entries/Decreasing-Diagrams.html).
  An Isabelle/HOL formalization of both the valley and the conversion versions,
  that is, of van Oostrom's *general* criterion. Machine-checked soundness of
  decreasing diagrams is therefore not new, and the Isabelle result covers a
  stronger theorem than `confluent_of_locallyDecreasing`.
- **Nagele and Zankl (2015).** *Certified Rule Labeling.* RTA 2015, LIPIcs 36,
  269–284, [doi:10.4230/LIPIcs.RTA.2015.269](https://doi.org/10.4230/LIPIcs.RTA.2015.269).
  Formalized in IsaFoR and integrated into the certifier CeTA. It checks
  decreasing-diagram confluence certificates (rule labeling plus relative
  termination) for left-linear TRSs. These are finite presentations of
  generally infinite ARSs. Extended version: Nagele, Felgenhauer and Zankl,
  LMCS 13(2:4), 2017. Certified checking of decreasing-diagram certificates
  is therefore not new either.
- **Endrullis, Klop and Overbeek (2018).** *Decreasing Diagrams with Two Labels
  Are Complete for Confluence of Countable Systems.* FSCD 2018, LIPIcs 108,
  14:1–14:15, [doi:10.4230/LIPIcs.FSCD.2018.14](https://doi.org/10.4230/LIPIcs.FSCD.2018.14).
  This is an existential completeness result for the original criterion
  ([claim 1](#three-different-completeness-claims)).
- **Endrullis, Ivanov and van Raamsdonk (2026).** *Decreasing Diagrams are
  Complete for Confluence.* arXiv:2610.06368 [cs.LO], v1 submitted
  5 October 2026, [arXiv:2610.06368](https://arxiv.org/abs/2610.06368).
  A preprint. According to its abstract, it answers van Oostrom's completeness
  question (RTA open problem 56) for confluent systems of arbitrary
  cardinality: three labels suffice, and two do not, already at ℵ₁. The
  abstract also says the development is machine-checked in Isabelle/HOL and
  Lean. This is existential completeness
  ([claim 1](#three-different-completeness-claims)), a separate question from
  checking a given certificate, which is what `ddcert` does. Only the abstract
  was read for these docs; the formal development was not inspected. Because a
  Lean formalization about decreasing diagrams exists there, do not describe
  this repository as the first Lean work on decreasing diagrams.
- **CPF/CeTA.** Sternagel and Thiemann, *The Certification Problem Format*
  (arXiv:1410.8220, 2014); Thiemann and Sternagel, *Certification of
  Termination Proofs Using CeTA* (TPHOLs 2009).

These docs do not claim that this repository's checker is the first certified
checker for decreasing-diagram certificates; CeTA's rule-labeling support
(Nagele and Zankl, above) is earlier. What this repository adds is narrower.
It is a Lean 4 development with an explicit finite certificate data type, a
canonical compressed form with proved round-trip properties, a self-contained semantics in which the
certificate defines the relation, and a regression corpus of positive and
negative artifacts. Whether that adds up to a contribution worth publishing
depends on comparison with the works above, and in particular on the gap
described in [What is formalized](#what-is-formalized).

If a benchmark from this corpus is later listed in an external collection,
such as the Confluence Problems database used by CoCo, that counts as
**external use** of the artifacts. It is not evidence of novelty.
