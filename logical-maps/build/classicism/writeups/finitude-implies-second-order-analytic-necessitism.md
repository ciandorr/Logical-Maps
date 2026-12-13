# Finitude ⇒ Second-Order Analytic Necessitism

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_implies_second_order_analytic_necessitism`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Conclusion

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.

## Proof

Fix $\sigma$. A real number structure at $\sigma$ has numbers on which its successor is injective and misses its zero, so by Dedekind finiteness and subrelations ([[finite-subrelations-and-minimal-instances]]) $\lambda x^\sigma\,.\,\top$ is not finite: $\operatorname{Real}_\sigma(\mathfrak R)$ implies the Axiom of Infinity at $\sigma$. Necessitating, the possibility of a real number structure at $\sigma$ gives $\Diamond\operatorname{AxInf}_\sigma$, hence Potential Infinity at $\sigma$ ([[potential-infinity-forms]]), which Finitude refutes ([[finitude-and-potential-infinity-e-incompatible]], whose argument applies at every type). So there could be no real number structure at any type, and every instance of Second-Order Analytic Necessitism holds because its antecedent is false.

## Notes

Through the results from Second-Order Analytic Necessitism, Finitude also gives Analytic Necessitism, the Necessity of Analysis, the Necessity of Second-Order Analysis and the Non-contingency of the Continuum Hypothesis, all vacuously.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-implies-second-order-analytic-necessitism.yaml</code></p>
