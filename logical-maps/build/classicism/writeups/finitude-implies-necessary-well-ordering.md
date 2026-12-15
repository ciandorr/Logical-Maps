# Finitude ⇒ □Well-Ordering

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_implies_necessary_well_ordering`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Conclusion

- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.

## Proof

Fix a type $\sigma$. By induction on the finite cardinality, every finite property $X$ is totally ordered by some $R$: for $\mathbf 0_\sigma$ any relation will do, and if $X y$ and $R^\prime$ totally orders $X-y$, then $R:=\lambda a\,b\,.\,(R^\prime ab\land a\ne y\land b\ne y)\lor b=y$ totally orders $X$, with $y$ last. Every subproperty of $X$ with an instance is finite and has an $R$-minimal instance ([[finite-subrelations-and-minimal-instances]]), so $R$ well-orders $X$. Finitude makes $\lambda x^\sigma\,.\,\top$ finite, so some relation well-orders the type.

This argument uses nothing beyond C. Finitude is necessary when true (the necessitated form of [[finitude-r]]), so necessitating the argument gives the boxed conclusion.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-implies-necessary-well-ordering.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
