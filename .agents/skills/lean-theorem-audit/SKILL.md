---
name: lean-theorem-audit
description: Audit new or materially changed Lean theorem statements and headline claims, or review a formal theorem for correctness.
---

# Audit a Lean theorem

Use the project’s pinned toolchain and dependencies. Follow all applicable repository
validation, Comparator, Palomar, and independent-review requirements. For a headline claim,
identify each public declaration needed to support it.

1. **Statement.** State the intended claim and its source, including quantifiers, scope, and
   assumptions. Use `#check @Namespace.theoremName` on the public import, with `pp.all` when
   useful. Compare the elaborated type with the intended claim and inspect definitions that
   affect its meaning. Check implicit hypotheses, typeclass assumptions, empty types, vacuous premises,
   domains, and integrability or totalized operations where material.
2. **Proof.** Build the target that contains the exact declaration at the revision under
   review. In a small, trusted audit file, import it through the public entry point and run
   `#print axioms Namespace.theoremName` for each selected declaration, using `lake env lean`
   in a Lake project. Compare transitive dependencies with the project’s allowlist. Without a
   project allowlist, permit only `propext`, `Classical.choice`, and `Quot.sound`. Reject
   `sorry`, `admit`, extra axioms, disabled kernel checks, and unsafe substitutes for
   proofs.
3. **Controls.** Check one meaningful instance where the premises hold or the result has a
   known value. Then change a material assumption or conclusion to make a deliberately wrong
   variant and check a counterexample or an expected rejection. Confirm that the rejection
   tests the intended condition. A failed tactic or a broken test is inconclusive about
   falsity. Keep controls in trusted temporary files outside tracked source.
4. **Receipt.** Record the exact commit, pinned toolchain and dependency revisions, entry
   points, commands, results, and remaining doubts. Give each check a `PASS`, `FAIL`, or
   `INCONCLUSIVE` status with the evidence. Use `FAIL` for a demonstrated mismatch or violated
   requirement and `INCONCLUSIVE` when evidence is missing or ambiguous. State which reviews
   actually occurred. Reserve claims of a new mathematical proof or human review for evidence
   that establishes them.

For a consequential novel result, consider having a different reviewer reconstruct the
necessary conditions from the source. Where the pinned toolchain supports it, consider
checking a separately specified Challenge against the candidate Solution with
`lake comparator --paranoid` in isolated Linux. Run untrusted candidate code only in an
isolated sandbox. Keep routine audits focused on affected claims and imports, using already
available project tooling.

[Millillion/verify-lean-theorem (MIT), workflow inspiration](https://github.com/Millillion/verify-lean-theorem) · [Lean Language Reference, Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
