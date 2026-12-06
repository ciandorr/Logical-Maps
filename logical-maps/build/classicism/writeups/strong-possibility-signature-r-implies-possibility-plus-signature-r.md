# Strong Possibility (signature Σ) ⇒ Possibility+ (signature Σ)

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.strong_possibility_signature_r_implies_possibility_plus_signature_r`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.</p>

## Premises

- **Strong Possibility (signature Σ).** Every closed sentence of the fixed signature consistent with its Maximalist Classicism is possible under the distinctness-preserving modality.

## Conclusion

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.

## Proof

By [[strong-possibility-signature-r-inconsistent]], any theory satisfying the premises proves $\bot$ and hence every instance of Possibility+ (signature Σ).
For a fixed signature Possibility+ instance put $A=\forall\bar x\, .\,D(\bar x)\to\Diamond P(\bar x)$, where $D$ says that the displayed individuals are pairwise distinct and differ from the individual constants occurring in $P$. The closed sentence $A$ is consistent with $\operatorname{Max}(C(\Sigma))$, since [[coalesced-definable-root-signature]] satisfies both. Signature Strong Possibility gives $\Diamond_{\ne}A$. A countertuple $\bar a$ to $A$ would satisfy $D(\bar a)\land\Box\neg P(\bar a)$. Testing $\Diamond_{\ne}A$ with $D(\bar a)$ gives an accessible point where $A\land\Diamond D(\bar a)$ holds. Necessity of identity gives $D(\bar a)$ there, including the disequalities with the named individuals. By 4 the transported tuple still satisfies $\Box\neg P(\bar a)$, contradicting $A$. With an empty guard the same test is $\top$.

## Notes

The argument applies to every signature, including the first-order signatures for which consistency of signature Strong Possibility remains open.

## Sources

- **Codex via Kodsi 26 Nov** — OpenAI Codex, prompted by Daniel Kodsi, distinctness-preserving proof, 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-possibility-signature-r-implies-possibility-plus-signature-r.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 37–39; §2.6, pp. 41–42
