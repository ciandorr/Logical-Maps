# Finitude ⇒ □Finite Weak Inextensibility

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_implies_necessary_finite_weak_inextensibility`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Conclusion

- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.

## Proof

Every relation of type $\bar\sigma t$ is a subrelation of $\lambda\bar x^{\bar\sigma}\,.\,\top$, so by Finitude and [[finite-subrelations-and-minimal-instances]] every relation is finite, in particular every weakly inextensible one.

This argument uses nothing beyond C. Finitude is necessary when true (the necessitated form of [[finitude-r]]), so necessitating the argument gives the boxed conclusion.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-implies-necessary-finite-weak-inextensibility.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
