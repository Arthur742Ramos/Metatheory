# Getting started

This page takes you to a first Lean file that uses the library. Every code block
below compiles against commit `70bae84` with `lake env lean`.

## Prerequisites

- Lean 4 through [elan](https://github.com/leanprover/elan). The pinned
  toolchain (`v4.24.0`) is installed automatically from `lean-toolchain`.
- Basic Lean 4 syntax. Some familiarity with the λ-calculus helps.

## Build

```bash
git clone https://github.com/Arthur742Ramos/Metatheory.git
cd Metatheory
lake build Metatheory ddcert
```

The targets are named explicitly, so the command works the same whether or not
`lakefile.toml` declares `defaultTargets` ([details](reproducibility.md#build)).

To check a scratch file against the built library:

```bash
lake env lean MyProofs.lean
```

## Your first proof

Create `MyProofs.lean`:

```lean
import Metatheory

open Metatheory.Lambda

-- Church–Rosser for β-reduction, used as a lemma.
example {M N₁ N₂ : Term} (h1 : M →* N₁) (h2 : M →* N₂) :
    ∃ P, (N₁ →* P) ∧ (N₂ →* P) :=
  confluence h1 h2
```

`→*` is scoped notation for `Metatheory.Lambda.MultiStep`. You get it through
`open Metatheory.Lambda`.

## De Bruijn indices

λ-terms use de Bruijn indices instead of variable names:

```text
Named:      λx. λy. x y
De Bruijn:  λ. λ. (var 1) (var 0)
                   │       └── bound by the inner λ (distance 0)
                   └── bound by the outer λ (distance 1)
```

```lean
import Metatheory

open Metatheory.Lambda
open Term

def exampleTerm : Term := lam (lam (app (var 1) (var 0)))

-- Scoped notation: `ƛ` for lam, infix `@` for app.
-- Parenthesize arguments: `var 1 @ var 0` parses `@var` as explicit application.
def exampleTerm' : Term := ƛ (ƛ ((var 1) @ (var 0)))

example : exampleTerm = exampleTerm' := rfl

-- M[N] substitutes N for index 0 in M. I is the identity ƛ (var 0).
example : (var 0)[I] = I := rfl
```

There is no α-equivalence to manage, because `λx.x` and `λy.y` are the same
term. `Term` derives `DecidableEq`.

## Multi-step reduction in `Lambda`

`Lambda.MultiStep` is its own inductive (`refl`, `step`), separate from the
generic `Rewriting.Star`. `Lambda/Generic.lean` connects the two.

```lean
import Metatheory

open Metatheory.Lambda

example {M N P : Term} (h1 : M →β N) (h2 : N →* P) : M →* P :=
  MultiStep.step h1 h2

example {M N P : Term} (h1 : M →* N) (h2 : N →* P) : M →* P :=
  MultiStep.trans h1 h2
```

## Using the generic framework

`Rewriting.Terminating r` is `WellFounded (fun a b => Plus r b a)`. A
decreasing measure is enough to prove it:

```lean
import Metatheory

open Rewriting

inductive MyStep : Nat → Nat → Prop where
  | dec : n > 0 → MyStep n (n - 1)

theorem MyStep.lt {a b : Nat} (h : MyStep a b) : b < a := by
  cases h; omega

theorem MyStep.plus_lt {a b : Nat} (h : Plus MyStep a b) : b < a := by
  induction h with
  | single h => exact h.lt
  | tail _ h ih => exact Nat.lt_trans h.lt ih

example : Terminating MyStep :=
  Subrelation.wf (fun h => MyStep.plus_lt h) (InvImage.wf id Nat.lt_wfRel.wf)
```

From here, `Rewriting.confluent_of_terminating_localConfluent` (Newman) needs
only a local-confluence proof. `StringRewriting/Confluence.lean` follows this
pattern for a real system.

## Suggested reading order

1. [`Rewriting/Basic.lean`](../Metatheory/Rewriting/Basic.lean): `Star`, `Diamond`, `Confluent`, `Terminating`
2. [`Rewriting/Diamond.lean`](../Metatheory/Rewriting/Diamond.lean): diamond ⇒ confluence
3. [`Lambda/Term.lean`](../Metatheory/Lambda/Term.lean): de Bruijn terms, shifting, substitution
4. [`Lambda/Parallel.lean`](../Metatheory/Lambda/Parallel.lean), [`Complete.lean`](../Metatheory/Lambda/Complete.lean), [`Confluence.lean`](../Metatheory/Lambda/Confluence.lean): Church–Rosser
5. [`STLC/Normalization.lean`](../Metatheory/STLC/Normalization.lean): Tait's method
6. [`Rewriting/DecreasingDiagrams.lean`](../Metatheory/Rewriting/DecreasingDiagrams.lean), then [decreasing-diagrams.md](decreasing-diagrams.md)

## Tips

- `#check @confluence` shows a theorem's full signature, including implicit
  arguments.
- Many names (`confluence`, `parRed_diamond`, `subject_reduction`) exist in
  several namespaces. Open only the namespace you mean, or use the fully
  qualified name.
- `#print axioms Name` shows what a theorem depends on
  ([audit](reproducibility.md#sorry-and-axiom-audit)).

## Next steps

- [Proof techniques](proof-techniques.md): how the main proofs work
- [Theorem map](theorem-map.md): what exists, grouped by question
- [Research agenda](research-agenda.md): open problems
