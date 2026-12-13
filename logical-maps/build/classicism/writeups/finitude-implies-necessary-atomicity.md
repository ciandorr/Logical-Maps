# Finitude ⇒ □Atomicity

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_implies_necessary_atomicity`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Conclusion

- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.

## Proof

This internalizes the argument that finite Boolean algebras are atomic. Fix a relational type $\tau$ and a non-bottom $x^\tau$. The property $P:=\lambda z^\tau\,.\,z\le_\tau x\land\neg(z\le_\tau\neg_\tau z)$ of non-bottom entities below $x$ has the instance $x$, and it is finite by Finitude at $\tau$ and [[finite-subrelations-and-minimal-instances]]. Since $\le_\tau$ is transitive and antisymmetric, $P$ has a $\le_\tau$-minimal instance $y$ (the same lemma). Then $y$ is an atom: if $z\le y$ and $z\ne y$, then $z$ is bottom, else $z$ would be an instance of $P$ below $y$; and a bottom $z$ is below $y$ and differs from the non-bottom $y$.

This argument uses nothing beyond C. Finitude is necessary when true (the necessitated form of [[finitude-r]]), so necessitating the argument gives the boxed conclusion.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-implies-necessary-atomicity.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
