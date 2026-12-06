# Strong Possibility (pure) ⇒ Possibility+ (pure)

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.strong_possibility_r_implies_possibility_plus_r`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 22 October and 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; checked by OpenAI Codex (GPT-6), a further independent agent checked the pure unary case, local monism and signature restrictions..</p>

## Premises

- **Strong Possibility (pure).** Each closed pure sentence consistent with Maximalist Classicism is possible under the distinctness-preserving modality.

## Conclusion

- **Possibility+ (pure).** The strengthened Possibility Maximalism schema for pure C-consistent formulas whose only free variables are the displayed individual variables; include the empty tuple.

## Proof

By [[strong-possibility-r-inconsistent]], any theory satisfying the premises proves $\bot$ and hence every instance of Possibility+ (pure).
Fix an instance $A=\forall\bar x\, .\,D(\bar x)\to\Diamond P(\bar x)$ of pure Possibility+, with $D$ the conjunction of the pairwise disequalities. This is a closed pure sentence consistent with pure Maximalism, since both hold in [[coalesced-single-individual-root]]. Strong Possibility therefore gives $\Diamond_{\ne}A$. If $A$ failed, some current tuple $\bar a$ would satisfy $D(\bar a)\land\Box\neg P(\bar a)$. Test $\Diamond_{\ne}A$ with the true proposition $D(\bar a)$, taking it to be $\top$ for an empty conjunction. This gives an accessible point satisfying $A\land\Diamond D(\bar a)$. By necessity of identity, possible joint distinctness entails current joint distinctness there. By 4, $\Box\neg P(\bar a)$ still holds there, contradicting $A$ at the transported tuple.

## Notes

The October argument uses the singleton-individual consequence of pure Strong Possibility in [[strong-possibility-and-infinity-e-incompatible]], together with the unary Possibility+ consequence of pure Maximalism. The argument above also works with signatures under their own consistency condition.

## Sources

- **Codex via Kodsi, 22 Oct** — OpenAI Codex, prompted by Daniel Kodsi, profile-root-construction, §6, 22 October 2026.
- **Codex via Kodsi, 26 Nov** — OpenAI Codex, prompted by Daniel Kodsi, direct distinctness-preserving proof, 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-possibility-r-implies-possibility-plus-r.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.6, pp. 41–42 and n. 61; Appendix E, p. 83
