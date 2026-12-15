# BF (type t) ∧ .3 ⇒ □.3

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_t_and_modal_dot_three_imply_necessary_modal_dot_three`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 11 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 11 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Conclusion

- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Proof

.3 is necessary *de re*: for all $p,q$, $\Box(\Box(\Box p\to q)\lor\Box(\Box q\to p))$, since each disjunct, being boxed, is necessary if true by 4. BF (type $t$), applied twice, with $X:=\lambda p\,.\,\forall q\,(\Box(\Box p\to q)\lor\Box(\Box q\to p))$ and then with the inner quantifier, moves both quantifiers inside the box.

## Notes

The same argument as [[barcan-t-and-modal-dot-two-imply-necessary-modal-dot-two]].

## Sources

- **Dorr 11 Dec** — Cian Dorr, suggestion of 11 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-and-modal-dot-three-imply-necessary-modal-dot-three.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K, T and 4.
