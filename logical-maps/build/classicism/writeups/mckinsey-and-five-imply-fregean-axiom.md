# McKinsey ∧ 5 ⇒ Fregean Axiom

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.mckinsey_and_five_imply_fregean_axiom`; produced by Standard modal logic; argument written out by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **5.** Every possible proposition is necessarily possible.

## Conclusion

- **Fregean Axiom.** Materially equivalent propositions are identical.

## Proof

5 gives B ([[modal-five-implies-modal-b]]), whose dual form is $\Diamond\Box q\to q$. Let $p$ be true. McKinsey gives $\Diamond\Box p\lor\Diamond\Box\neg p$, and the second disjunct would give $\neg p$ by B; so $\Diamond\Box p$. Then 5 at $\Box p$ gives $\Box\Diamond\Box p$, and the necessitation of B at $p$ turns this into $\Box p$. So every truth is necessary. If $p\leftrightarrow q$, it is a truth, so necessary, and necessarily equivalent propositions are identical in C.

## Notes

S5 with McKinsey is the trivial modal logic. It sharpens Grz + 5 ⇒ the Fregean Axiom, which the map derives through Truths are ND-necessary; now Grz gives McKinsey.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/mckinsey-and-five-imply-fregean-axiom.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
