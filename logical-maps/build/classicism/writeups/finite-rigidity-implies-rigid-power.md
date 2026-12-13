# Finite Rigidity ⇒ Rigid Power

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finite_rigidity_implies_rigid_power`; produced by Cian Dorr, 2 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Proof

Fix the type tuple and a rigid $F$. Finite Rigidity makes $F$ [[finite-relations|finite]], and the [[internally-finite-rigid-power|internally finite bound lemma]] then makes the power property $\lambda X\, .\,\operatorname{Rigid}(X)\land X\le F$ rigid.

## Sources

- **Dorr 2 Dec** — Cian Dorr, suggestion of 2 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finite-rigidity-implies-rigid-power.yaml</code></p>
