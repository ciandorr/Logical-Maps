# BF (type t) ∧ .2 ⇒ □.2

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_t_and_modal_dot_two_imply_necessary_modal_dot_two`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Conclusion

- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.

## Proof

.2 is necessary *de re*: for each $p$, $\Box(\Diamond\Box p\to\Box\Diamond p)$. For if some world $w$ had $\Diamond\Box p\land\Diamond\Box\neg p$, the evaluation point would have both by 4, against the convergence form of .2. BF (type $t$) with $X:=\lambda p\,.\,\Diamond\Box p\to\Box\Diamond p$ moves the quantifier inside the box.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-and-modal-dot-two-imply-necessary-modal-dot-two.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
