# BF (type t) ∧ McKinsey ∧ .2 ⇒ □McKinsey

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_t_mckinsey_and_modal_dot_two_imply_necessary_mckinsey`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Conclusion

- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Proof

Given .2, McKinsey is necessary *de re*. By McKinsey, $\Diamond\Box p\lor\Diamond\Box\neg p$. .2 at $\Box p$ gives $\Diamond\Box\Box p\to\Box\Diamond\Box p$, that is, $\Diamond\Box p\to\Box\Diamond\Box p$ by 4, and likewise for $\neg p$; so $\Box(\Diamond\Box p\lor\Diamond\Box\neg p)$, the settled form at $p$ under a box. BF (type $t$) moves the quantifier inside the box.

## Notes

In a full action model with finitely many arrows, McKinsey and .2 together say that some dead end is seen from every world, so every world sees a dead end; McKinsey alone need not be necessary ([[mckinsey]]).

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-mckinsey-and-modal-dot-two-imply-necessary-mckinsey.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
