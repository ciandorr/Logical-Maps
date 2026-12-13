# Everything Entails Its ND-Necessity ∧ Irrecoverability ⇒ Grz

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.everything_entails_its_nd_necessity_and_irrecoverability_imply_grz`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Everything Entails Its ND-Necessity.** Every proposition entails that it is ND-necessary.
- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Conclusion

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.

## Proof

Let $p$ be true. Irrecoverability gives a world $x$ with $p$ and, for every $q$ true there, $\Box(\neg p\to\Box(p\to\Diamond q))$. By Everything Entails Its ND-Necessity, $p$ is ND-necessary at $x$: some $s$ true at $x$ has $\Box(\Diamond s\to p)$. Suppose a world $y$ after $x$ has $\neg p$ and a world $z$ after $y$ has $p$. Irrecoverability with $q:=s$ gives $\Diamond s$ at $z$, so $\Diamond s$ at $y$ by 4, so $p$ at $y$, a contradiction. So $\Box(\neg p\to\Box\neg p)$ at $x$, and $x$ witnesses Grz for $p$.

## Notes

Truths are ND-necessary at the evaluation world does not suffice: in a full model whose root sees a two-world cluster, the root has Truths are ND-necessary and Irrecoverability, but Grz fails for the proposition true at the root and at one world of the cluster.

## Sources

- **Dorr and Claude 7 Dec** — Cian Dorr and Claude Opus 5.5 (Anthropic), discussion of 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/everything-entails-its-nd-necessity-and-irrecoverability-imply-grz.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
