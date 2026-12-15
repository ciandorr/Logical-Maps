# Finitude ⇒ □Rigid Comprehension

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_implies_necessary_rigid_comprehension`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Conclusion

- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.

## Proof

Fix a tuple of types $\bar\sigma$. By induction on the finite cardinality $Z$, every $X$ with $ZX$ is coextensive with a rigid relation. For $\mathbf 0_{\bar\sigma}$, $X$ is coextensive with $\lambda\bar x\,.\,\bot$, which is rigid, trivially persistent and inextensible. If $X\bar y$ and $Z(X-\bar y)$, let $Y^\prime$ be rigid and coextensive with $X-\bar y$, and put $Y:=\lambda\bar x\,.\,Y^\prime\bar x\lor\bar x=\bar y$, which is coextensive with $X$. The haecceity $\lambda\bar x\,.\,\bar x=\bar y$ is rigid ([[haecceities-rigid]], whose argument works for tuples), and a union of two rigid relations is rigid: necessarily each is persistent and so is the union, and if every instance of the union is necessarily an instance of $X$, then each is below $X$ by its inextensibility, so the union is too; rigidity being necessary when true ([[rigid-necessary]]), this reasoning holds at every world. By Finitude and [[finite-subrelations-and-minimal-instances]] every relation is finite, so every relation is coextensive with a rigid one.

This argument uses nothing beyond C. Finitude is necessary when true (the necessitated form of [[finitude-r]]), so necessitating the argument gives the boxed conclusion.

## Notes

Keeps adding haecceities: a finite relation is coextensive with a finite disjunction of haecceities. With [[rigid-comprehension-r]] and [[finite-rigidity-r]] this shows that Finitude is equivalent to Rigid Comprehension together with Finite Rigidity.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-implies-necessary-rigid-comprehension.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
