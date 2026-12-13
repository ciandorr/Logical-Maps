# Weak Rigid Comprehension ∧ Finite Weak Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.weak_rigid_comprehension_and_finite_weak_rigidity_imply_finitude`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

At each tuple of types $\bar\sigma$, Weak Rigid Comprehension gives a weakly rigid $Y$ coextensive with $\lambda\bar x^{\bar\sigma}\,.\,\top$. Finite Weak Rigidity makes $Y$ [[finite-relations|finite]], and a finite cardinality that holds of a relation holds of every coextensive one, so $\lambda\bar x\,.\,\top$ is finite.

## Notes

Replaces the two results that Weak Rigid Comprehension, Finite Weak Rigidity and the Axiom of Infinity (type $e$, type $t$) are jointly inconsistent; those follow through [[finitude-and-potential-infinity-e-incompatible]] and [[finitude-and-potential-infinity-t-incompatible]].

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/weak-rigid-comprehension-and-finite-weak-rigidity-imply-finitude.yaml</code></p>
