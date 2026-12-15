# Grz ⇒ Everything Entails Its ND-Necessity

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.grz_implies_everything_entails_its_nd_necessity`; produced by Cian Dorr, 7 December 2026 (the argument for Truths are ND-necessary); strengthened to the entailment form by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.

## Conclusion

- **Everything Entails Its ND-Necessity.** Every proposition entails that it is ND-necessary.

## Proof

Let $p$ be any proposition and put $z:=p\land\neg\Box_{\ne}p$. Wherever $z$ holds, $\neg\Box_{\ne}p$ says that every true $r$ has $\Diamond(\Diamond r\land\neg p)$; instantiating at $r:=z$ gives a later world with $\neg p$, so with $\neg z$, from which $z$ is possible. So $\Box(z\to\Diamond(\neg z\land\Diamond z))$: $z$ is necessarily self-recurring, and Grz in its self-recurrence form gives $\Box\neg z$, that is, $\Box(p\to\Box_{\ne}p)$.

## Notes

Cian Dorr gave the argument that Grz implies Truths are ND-necessary (7 December 2026): a true proposition necessarily impossible if false is ND-necessary, since it is ND-necessarily possible and ND-necessarily impossible if false; and if $p$ were true but not ND-necessary, Grz applied to $p\land\neg\Box_{\ne}p$ would give a world where that conjunction is true and ND-necessary, which is absurd. Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, strengthened the conclusion to the entailment form.

## Sources

- **Dorr 7 Dec** — Cian Dorr, suggestion of 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/grz-implies-everything-entails-its-nd-necessity.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
