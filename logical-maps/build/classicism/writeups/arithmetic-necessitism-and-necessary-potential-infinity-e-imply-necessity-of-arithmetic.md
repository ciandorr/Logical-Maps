# Arithmetic Necessitism with a necessarily Peano counting type

Assume Arithmetic Necessitism and necessary Potential Infinity at a counting
type $\kappa$. Then the Necessity of Arithmetic holds at every counting type.
The two map records take $\kappa=e$ and $\kappa=t$.

**At $\kappa$.** In C, $I^*_\kappa$ is equivalent to Potential Infinity at
$\kappa$, so $\Box I^*_\kappa$, and Arithmetic Necessitism makes
$\mathbb N_\kappa$ rigid. Its weak inextensibility is the conclusion of
Goodsell's Lemma 8 for every property of numbers, and that lemma is the only
use of Countable Boolean Completeness in his proof of Theorem 9. His induction
therefore gives $\Box(I_\kappa\to A)\lor\Box(I_\kappa\to\neg A)$ for every
arithmetical sentence $A$ at $\kappa$; since $\Box I_\kappa$, either $\Box A$
or $\Box\neg A$.
[Frege arithmetic and its guard](../index.html#background/arithmetic) ·
[Goodsell's Lemma 8 and Theorem 9](countable-boolean-completeness-implies-necessity-of-arithmetic.html)

**At another type $\sigma$.** Let $A$ be an arithmetical sentence at $\sigma$,
and $A_\kappa$ the same sentence at $\kappa$. Suppose $I_\sigma$. Then
$I^*_\sigma$, and both number systems are Peano. The least relation containing
the two zeros and closed under taking successors on both sides is a bijection
between the two kinds of number, by the two induction principles, injectivity
of successor, and the fact that zero is not a successor; this is the
natural-number part of the map's isomorphism proof for real number structures.
It respects sum and product, whose graphs are fixed by the same recursions,
and so it preserves every arithmetical formula: $A\leftrightarrow A_\kappa$.
This holds necessarily, so whichever of $\Box A_\kappa$ and $\Box\neg A_\kappa$
holds gives $\Box(I_\sigma\to A)$ or $\Box(I_\sigma\to\neg A)$.
[Cross-type isomorphism](../index.html#background/arithmetic/real-structures-isomorphic)

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026. Two further GPT-6 agents independently checked the ordinary proof.

## Paper references

- **Background: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — Definitions 3–9, Frege arithmetical sentences
