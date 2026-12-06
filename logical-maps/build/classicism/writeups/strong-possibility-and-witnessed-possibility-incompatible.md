# Strong Possibility (pure) ∧ Witnessed Possibility ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.strong_possibility_and_witnessed_possibility_incompatible`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.</p>

## Premises

- **Strong Possibility (pure).** Each closed pure sentence consistent with Maximalist Classicism is possible under the distinctness-preserving modality.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Pure Strong Possibility alone gives the contradiction by [[strong-possibility-r-inconsistent]].
Fix a nonindividual constant $c$ as in the map's signature convention, and let $b$ be any nonzero closed pure proposition. For a variable $X$ of its type put $T(X)=\forall\bar z\, .\,X[\bar z]$, with $T(X)=X$ at type $t$. The two pure formulas $\Diamond(b\land T(X))$ and $\Diamond(b\land\neg T(X))$ have current witnesses, respectively the constant top and bottom relations of that type, since $\Diamond b$. Applying Witnessed Possibility to each formula with the same $c$, and then applying 4, gives both $\Diamond(b\land T(c))$ and $\Diamond(b\land\neg T(c))$. Thus $T(c)$ splits every such $b$ into two nonzero parts. But pure Strong Possibility makes the conjunction of the Fregean Axiom with exactly one individual a nonzero Boolean atom, by the finite Fregean cell argument in [[maximalism-signature-incompatible-with-strong-possibility-pure]]. This contradicts the splitting assertion.

## Notes

The splitting argument applies to every nonzero closed pure proposition. It uses just Witnessed Possibility, whose antecedent requires a current witness.

## Sources

- **Codex via Kodsi 26 Nov** — OpenAI Codex, prompted by Daniel Kodsi, 26 November 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-possibility-and-witnessed-possibility-incompatible.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, pp. 38–39; §2.6, p. 42
