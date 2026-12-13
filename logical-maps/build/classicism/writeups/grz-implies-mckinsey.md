# Grz ⇒ McKinsey

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.grz_implies_mckinsey`; produced by Standard modal logic; argument written out by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.

## Conclusion

- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Proof

We show the settled form, $\Diamond(\Box p\lor\Box\neg p)$. One of $p,\neg p$ is true; call it $q$. Grz gives a world $x$ with $q\land\Box(\neg q\to\Box\neg q)$. If $\Box q$ holds at $x$, then $\Diamond\Box q$. Otherwise some world $y$ after $x$ has $\neg q$, so $\Box\neg q$ holds at $y$, and $\Diamond\Box\neg q$ by 4. Either way $\Diamond\Box p\lor\Diamond\Box\neg p$.

## Notes

S4Grz contains S4.1.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/grz-implies-mckinsey.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
