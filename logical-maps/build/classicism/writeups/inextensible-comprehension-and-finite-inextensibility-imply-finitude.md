# Inextensible Comprehension ∧ Finite Inextensibility ⇒ Finitude

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.inextensible_comprehension_and_finite_inextensibility_imply_finitude`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

At each tuple of types $\bar\sigma$, Inextensible Comprehension gives a inextensible $Y$ coextensive with $\lambda\bar x^{\bar\sigma}\,.\,\top$. Finite Inextensibility makes $Y$ [[finite-relations|finite]], and a finite cardinality that holds of a relation holds of every coextensive one, so $\lambda\bar x\,.\,\top$ is finite.

## Notes

Replaces the two results that Inextensible Comprehension, Finite Inextensibility and the Axiom of Infinity (type $e$, type $t$) are jointly inconsistent; those follow through [[finitude-and-potential-infinity-e-incompatible]] and [[finitude-and-potential-infinity-t-incompatible]].

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/inextensible-comprehension-and-finite-inextensibility-imply-finitude.yaml</code></p>
