# Proof techniques

This page explains the proof methods used in the core development and where
each one appears. For a list of results, see the [theorem map](theorem-map.md).
Lean names below are exact; some signatures are simplified for reading, and
the sources are linked.

## Contents

1. [Diamond property and parallel reduction](#1-diamond-property-and-parallel-reduction)
2. [Newman's lemma](#2-newmans-lemma)
3. [Hindley–Rosen lemma](#3-hindleyrosen-lemma)
4. [Decreasing diagrams](#4-decreasing-diagrams)
5. [Logical relations (Tait's method)](#5-logical-relations-taits-method)
6. [Summary](#summary)

---

## 1. Diamond property and parallel reduction

### The problem

Church–Rosser says that if `M →* N₁` and `M →* N₂`, then `N₁ →* P` and
`N₂ →* P` for some `P`. Single-step β does **not** have the diamond property,
so the obvious induction fails. Write `I = λy.y` and take
`M = (λx. x x) (I I)`:

```text
                (λx. x x) (I I)
                /             \
       outer redex           inner redex
              ↓                 ↓
       (I I) (I I)          (λx. x x) I
              ↓ 2 steps         ↓ 1 step
             I I       =       I I
```

Contracting the outer redex copies the inner one. The left branch then needs
two steps to catch up with the right branch, which needs one, so no single
step closes the diagram.

### Parallel reduction

`ParRed` (notation `⇒`) contracts any set of existing redexes at once:

```lean
inductive ParRed : Term → Term → Prop where
  | var  : ParRed (var n) (var n)
  | app  : ParRed M M' → ParRed N N' → ParRed (app M N) (app M' N')
  | lam  : ParRed M M' → ParRed (lam M) (lam M')
  | beta : ParRed M M' → ParRed N N' → ParRed (app (lam M) N) (M'[N'])
```

It is reflexive, contains single-step β, and is contained in `→*`. So its
reflexive–transitive closure equals `→*`.

### Complete development (Takahashi)

```lean
def complete : Term → Term
  | var n => var n
  | lam M => lam (complete M)
  | app (lam M) N => (complete M)[complete N]   -- contract the redex
  | app M N => app (complete M) (complete N)
```

The key lemma, `Metatheory.Lambda.par_complete` in
[`Lambda/Complete.lean`](../Metatheory/Lambda/Complete.lean), is:

```lean
theorem par_complete {M N : Term} (h : M ⇒ N) : N ⇒ complete M
```

Whatever subset of redexes produced `N`, contracting what remains reaches
`complete M` in one parallel step. So any `N₁ ⇐ M ⇒ N₂` closes at
`complete M`, which gives the diamond property
(`Metatheory.Lambda.parRed_diamond`, in
[`Lambda/Generic.lean`](../Metatheory/Lambda/Generic.lean)).
`Rewriting.confluent_of_diamond` then gives confluence.

Files: `Lambda/Parallel.lean`, `Lambda/Complete.lean`, `Lambda/Diamond.lean`,
`Lambda/Confluence.lean`. The same pattern appears in `CL/`, `STLCext/`,
`STLCextBool/` and `SystemF/`.

---

## 2. Newman's lemma

```lean
theorem Rewriting.confluent_of_terminating_localConfluent {r : α → α → Prop}
    (hterm : Terminating r) (hlc : LocalConfluent r) : Confluent r
```

`LocalConfluent r` says that one-step peaks `b ← a → c` can be joined, using
any number of steps.

### Why termination is needed

Without termination, local confluence does not imply confluence. The standard
counterexample is:

```text
a ← b ⇄ c → d
```

Every one-step peak can be joined. At `b`, the peak `a ← b → c` joins at `a`
through `c → b → a`. At `c`, the peak `b ← c → d` joins at `d` through
`b → c → d`. But `a` and `d` are distinct normal forms reachable from `b`, so
the system is not confluent. The cycle `b ⇄ c` is what breaks termination.

### Proof idea

Use well-founded induction on the start of the divergence, along the converse
of `Plus r`. Split each branch into its first step and the rest, join the first
steps by local confluence, and close the two remaining smaller diagrams with
the induction hypothesis.

### Applications

- [`TRS/Confluence.lean`](../Metatheory/TRS/Confluence.lean): a size measure
  for termination, plus a case analysis for local confluence.
- [`StringRewriting/Confluence.lean`](../Metatheory/StringRewriting/Confluence.lean):
  a length measure, plus critical-pair analysis.
- [`TRS/FirstOrder/Confluence.lean`](../Metatheory/TRS/FirstOrder/Confluence.lean):
  the critical pair lemma combined with Newman gives Knuth–Bendix
  (`confluent_of_terminating_criticalPairsJoinable`).

---

## 3. Hindley–Rosen lemma

```lean
theorem Rewriting.confluent_union {r s : α → α → Prop} :
    Confluent r → Confluent s → Commute r s → Confluent (Union r s)
```

`Union r s a b := r a b ∨ s a b`. In
[`HindleyRosen.lean`](../Metatheory/Rewriting/HindleyRosen.lean),
`Commute r s` is a **strong, single-step** condition:

```lean
def Commute (r s : α → α → Prop) : Prop :=
  (∀ a b c, r a b → s a c → ∃ d, s b d ∧ r c d) ∧   -- one-step diamond between r and s
  (∀ a b c, s a b → r b c → ∃ d, r a d ∧ s d c) ∧   -- s;r can be reordered to r;s
  (∀ a b c, r a b → s b c → ∃ d, s a d ∧ r d c)     -- r;s can be reordered to s;r
```

The textbook Hindley–Rosen lemma only needs `r*` and `s*` to commute. The
version here has a stronger hypothesis, so it applies to fewer pairs of
relations. Keep this in mind before using it for, say, β ∪ η.

---

## 4. Decreasing diagrams

Each step carries a label from a well-founded order. Peaks must close with
"smaller" steps, and confluence follows even without termination.

The Lean statement:

```lean
theorem Rewriting.confluent_of_locallyDecreasing
    {r : LabeledARS α L} {lt : L → L → Prop}
    (wf : WellFounded lt) (hld : LocallyDecreasing r lt) :
    Confluent (LabeledUnion r)
```

```text
          a
     l₁ /   \ l₂
       b     c
        \   /           every label on both closing paths
  (< l₁ ∧ < l₂)         is below l₁ AND below l₂
          d
```

This is a **symmetric strict** variant. It is stronger than van Oostrom's
condition, which allows one facing step labeled `l₂` on the left side (and
`l₁` on the right) and needs only "below `l₁` or below `l₂`" after it. As a
result, some finite confluent systems cannot be handled.
[decreasing-diagrams.md](decreasing-diagrams.md#what-is-formalized) gives a
counterexample and the consequences for the certificate checker.

The proof goes through semi-confluence, by well-founded induction on the label
of the single step together with a strip lemma (`joinable_of_starPred_lt`).

Files: [`Rewriting/DecreasingDiagrams.lean`](../Metatheory/Rewriting/DecreasingDiagrams.lean),
and the certificate layer in `DecreasingDiagramsCertificate.lean`.

---

## 5. Logical relations (Tait's method)

### Goal

```lean
theorem Metatheory.STLC.strong_normalization :
    HasType Γ M A → SN M
```

Here `SN M` is `Acc` along converse β-steps.

### Why direct induction fails

In `app M N` with `M : A → B`, the induction hypothesis says `M` and `N` are
SN. That does not show `app M N` is SN, because `M` may reduce to a λ and
create a new redex whose contractum is not a subterm.

### Reducibility

Define a stronger predicate by recursion on **types**
([`STLC/Normalization.lean`](../Metatheory/STLC/Normalization.lean)):

```lean
def Reducible : Ty → Term → Prop
  | Ty.base _, M => SN M
  | Ty.arr A B, M => ∀ N, Reducible A N → Reducible B (Term.app M N)
```

The reducibility conditions are proved together by induction on the type:

1. **CR1** (`cr1_reducible_sn`): reducible terms are SN.
2. **CR2** (`cr2_reducible_red`): reducibility is preserved by reduction. If
   `Reducible A M` and `M →β N`, then `Reducible A N`.
3. **CR3**: a neutral term all of whose one-step reducts are reducible is
   itself reducible. In particular, variables are reducible.

### Fundamental lemma

```lean
theorem Metatheory.STLC.fundamental_lemma :
    HasType Γ M A → ReducibleSubst Γ σ → Reducible A (applySubst σ M)
```

`ReducibleSubst Γ σ` means each `σ n` is reducible at type `Γ[n]`. The identity
substitution qualifies by CR3, so `Reducible A M`, and CR1 gives `SN M`.

The hardest case is the β-redex, `reducible_app_lam`: `(λM) N` is reducible
when `M[N]` is. Its proof is a nested induction on `SN M`, `SN N`, and the SN
of each further argument at arrow types.

System F (`SystemF/StrongNormalization.lean`) uses Girard's reducibility
candidates, with relational environments for type variables. `STLCext` repeats
Tait's method for products and sums. `STLCextBool` obtains SN by erasing into
`STLCext`.

---

## Summary

| Technique | Use it when | Core idea | Main use here |
|---|---|---|---|
| Parallel reduction | non-terminating calculi | contract redexes simultaneously; reach `complete M` | `Lambda`, `CL`, `STLCext*`, `SystemF` |
| Newman | terminating systems | local confluence + termination | `TRS`, `StringRewriting`, `TRS/FirstOrder` |
| Hindley–Rosen | unions of relations | confluent + commuting ⇒ confluent union | `Rewriting/HindleyRosen.lean` |
| Decreasing diagrams | labeled, possibly non-terminating systems | peaks close with smaller labels | `Rewriting/DecreasingDiagrams*.lean` |
| Logical relations | normalization | induction on types, not terms | `STLC`, `STLCext`, `SystemF` |

## Further reading

- Takahashi, *Parallel Reductions in λ-Calculus*, Information and Computation 118 (1995)
- Barendregt, *The Lambda Calculus: Its Syntax and Semantics* (1984), ch. 3
- Terese, *Term Rewriting Systems* (2003), incl. §14.2 on decreasing diagrams
- Girard, Lafont and Taylor, *Proofs and Types* (1989), ch. 6 and 14
- van Oostrom, *Confluence by Decreasing Diagrams*, TCS 126 (1994); see [related work](decreasing-diagrams.md#related-work) for formalizations
