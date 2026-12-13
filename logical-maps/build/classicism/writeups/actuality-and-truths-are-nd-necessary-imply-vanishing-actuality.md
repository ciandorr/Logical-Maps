# Actuality ∧ Truths are ND-necessary ⇒ Vanishing Actuality

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.actuality_and_truths_are_nd_necessary_imply_vanishing_actuality`; produced by Claude Opus 5.5 (Anthropic), 7 December 2026, from a suggestion of Cian Dorr; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Actuality.** There is a true proposition that entails every true proposition.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.

## Conclusion

- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.

## Proof

Let $n$ be a true proposition entailing every truth, by Actuality. By Truths are ND-necessary, $\Box_{\ne}n$: some true $q$ has $\Box(\Diamond q\to n)$. As $q$ is true, $n\le q$, so by 4, at any world where $\Diamond n$ holds, $\Diamond q$ holds, and so $n$. Thus $\Box(\Diamond n\to n)$, and $n$ witnesses Vanishing Actuality.

## Sources

- **Dorr 4 Dec** — Cian Dorr, suggestion of 4 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/actuality-and-truths-are-nd-necessary-imply-vanishing-actuality.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
