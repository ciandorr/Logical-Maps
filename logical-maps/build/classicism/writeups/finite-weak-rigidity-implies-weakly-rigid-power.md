# Finite Weak Rigidity ⇒ Weakly Rigid Power

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finite_weak_rigidity_implies_weakly_rigid_power`; produced by Cian Dorr, 2 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.

## Conclusion

- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.

## Proof

Fix the type tuple and a weakly rigid $F$. Finite Weak Rigidity makes $F$ [[finite-relations|finite]], and the [[internally-finite-rigid-power|internally finite bound lemma]] then makes the power property $\lambda X\, .\,\operatorname{WeaklyRigid}(X)\land X\le F$ rigid, and so weakly rigid.

## Sources

- **Dorr 2 Dec** — Cian Dorr, suggestion of 2 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finite-weak-rigidity-implies-weakly-rigid-power.yaml</code></p>
