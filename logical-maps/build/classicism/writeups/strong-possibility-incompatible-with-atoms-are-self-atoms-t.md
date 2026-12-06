# Strong Possibility (pure) ∧ Atoms are self-atoms (type t) ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.strong_possibility_incompatible_with_atoms_are_self_atoms_t`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.</p>

## Premises

- **Strong Possibility (pure).** Each closed pure sentence consistent with Maximalist Classicism is possible under the distinctness-preserving modality.
- **Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Pure Strong Possibility alone gives the contradiction by [[strong-possibility-r-inconsistent]].
Take the closed pure sentence $B$ used in [[strong-possibility-incompatible-with-barcan-t]]: $\Box\mathrm{ND}_t$, exactly one individual and exactly four propositions. Steps (1)–(3) of that proof establish $\vdash_C B\to\Box B$ and show that Strong Possibility (pure) gives $\operatorname{Atom}_t(B)$. At every $B$-point $B=\top$ and the four-element propositional algebra has a proper nonzero element. Hence $\vdash_C B\to\neg\operatorname{Atom}_t(B)$. A self-atom must be possible and necessarily an atom wherever true, so C proves $\neg\operatorname{SelfAtom}_t(B)$. The atom $B$ therefore refutes the proposed bridge.

## Notes

The same two-world cell applies in a fixed signature with finitely many relational constants after fixing their values at bottom; see the write-up of [[coalesced-definable-root-signature]]. Pure Strong Possibility alone remains open.

## Sources

- **Codex via Kodsi 26 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, finite-cell application of 26 November 2026.
- **Codex via Kodsi 28 Oct** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, finite-c5-profile-cells and signature-sp-barcan, 22 October 2026, and Strong Possibility, explicit Barcan failures and the signature boundary, 28 October 2026, §§2–3, in Daniel Kodsi's pull request 21.

<p class='cert'>Record: <code>topics/classicism/results/strong-possibility-incompatible-with-atoms-are-self-atoms-t.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.6, p. 42. Strong Possibility and the distinctness-preserving modality.
