# Vanishing Actuality ⇒ Truths are ND-necessary

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.vanishing_actuality_implies_truths_are_nd_necessary`; produced by Claude Opus 5.5 (Anthropic), 7 December 2026, from a suggestion of Cian Dorr; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.

## Conclusion

- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.

## Proof

Let $n$ witness Vanishing Actuality, and let $p$ be true. Then $n\le p$, since $n$ entails every truth. Take $n$ as the witness for $\Box_{\ne}p$: it is true, and $\Box(\Diamond n\to p)$, since at any world where $\Diamond n$ holds, $n$ holds by $\Box(\Diamond n\to n)$, and so does $p$ by $n\le p$.

## Sources

- **Dorr 4 Dec** — Cian Dorr, suggestion of 4 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/vanishing-actuality-implies-truths-are-nd-necessary.yaml</code></p>
