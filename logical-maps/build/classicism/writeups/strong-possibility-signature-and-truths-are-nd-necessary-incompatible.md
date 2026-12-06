# Strong Possibility (signature Σ) ∧ Truths are ND-necessary ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.strong_possibility_signature_and_truths_are_nd_necessary_incompatible`; produced by Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 23 September 2026, adapting the recorded pure-language proof; the observation prompting the pass is Cian Dorr’s; recorded by Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 23 September 2026.</p>

## Premises

- **Strong Possibility (signature Σ).** Every closed sentence of the fixed signature consistent with its Maximalist Classicism is possible under the distinctness-preserving modality.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Signature Strong Possibility alone gives the contradiction by [[strong-possibility-signature-r-inconsistent]]. Let $Z$ be the closed pure sentence $\forall xy\, .\,x\ne y\to\Diamond(x\ne y\land E_2)$, where $E_2$ says that there are exactly two individuals: a closed instance of Possibility+ (pure). Both $Z$ and $\neg Z$ are consistent with Max(C(Σ)): the constant-indexed coalesced root satisfies Possibility Maximalism (signature Σ) and Possibility+ (pure), hence $Z$, and the maximalist coalesced root satisfies Possibility Maximalism (signature Σ) and refutes exactly this instance of Possibility+ (pure). Since $Z$ is pure it is a sentence of $\mathcal L(\Sigma)$. Let $P$ be whichever of $Z$, $\neg Z$ is false. Strong Possibility (signature Σ) gives $\Diamond_{\ne}P$. Truths are ND-necessary, applied to the truth $\neg P$, gives $\Box_{\ne}\neg P$, which is $\neg\Diamond_{\ne}P$.

## Notes

The original proof treats the signature schema directly. The two recorded Possibility Maximalism (signature Σ) roots witness that Max(C(Σ)) decides neither $Z$ nor $\neg Z$. Their signatures have infinitely many individual names and a relational name. The collapse holds at both roots and excludes a distinctness-preserving visit to a current falsehood. The full signature result also follows from [[strong-possibility-signature-r-inconsistent]].

## Revisions

- **2026-10-30** (Claude Opus 5.5 (Anthropic), at Cian Dorr's direction) — Id renamed from strong-possibility-signature-and-distinctness-preserving-collapse-incompatible, to match the current principle names.

## Sources

- **Dorr 23 Sep** — Cian Dorr, observation of 23 September 2026; proof as recorded.
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, §2.6, p. 42; Appendix E, p. 83.

<p class='cert'>Record: <code>topics/classicism/results/strong-possibility-signature-and-truths-are-nd-necessary-incompatible.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.6, p. 42; Appendix E, p. 83. Strong Possibility and the observation that the coalesced-sum roots validate the collapse.
