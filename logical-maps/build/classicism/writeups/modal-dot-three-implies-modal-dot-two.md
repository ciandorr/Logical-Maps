# .3 ⇒ .2

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.modal_dot_three_implies_modal_dot_two`; produced by Standard modal logic; argument written out by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 11 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 11 December 2026.</p>

## Premises

- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Conclusion

- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Proof

Suppose $\Diamond\Box p$ and $\Diamond\Box\neg p$. Apply .3 to $\Box p$ and $\Box\neg p$: $\Box(\Box\Box p\to\Box\neg p)$ or $\Box(\Box\Box\neg p\to\Box p)$. In the first case, by 4, $\Box(\Box p\to\Box\neg p)$, so $\Diamond\Box p$ gives $\Diamond(\Box p\land\Box\neg p)$ and so $\Diamond\Box\bot$, against T. The second case is symmetric. So the convergence form of .2 holds.

## Notes

S4.3 contains S4.2.

## Sources

- **Dorr 11 Dec** — Cian Dorr, suggestion of 11 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/modal-dot-three-implies-modal-dot-two.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K, T and 4.
