# BF (type t) ∧ Axiom of Infinity (type t) ∧ Finite Weak Rigidity ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_and_axiom_of_infinity_t_incompatible_with_finite_weak_rigidity`; produced by Cian Dorr, 2 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

BF at type $t$ makes $\lambda p^t\, .\,\top$ weakly rigid (Background). Finite Weak Rigidity at type $t\to t$ makes it [[finite-relations|finite]], which the Axiom of Infinity at type $t$ denies.

## Sources

- **Dorr 2 Dec** — Cian Dorr, suggestion of 2 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-and-axiom-of-infinity-t-incompatible-with-finite-weak-rigidity.yaml</code></p>
