# BF (type t) ∧ Everything Entails Its ND-Necessity ⇒ □Truths are ND-necessary

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_t_and_everything_entails_its_nd_necessity_imply_necessary_truths_are_nd_necessary`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Everything Entails Its ND-Necessity.** Every proposition entails that it is ND-necessary.

## Conclusion

- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.

## Proof

Apply BF (type $t$) with $X:=\lambda p\,.\,p\to\Box_{\ne}p$: from $\forall p\,.\,\Box Xp$ it gives $\Box\forall p\,.\,Xp$.

## Sources

- **Dorr and Claude 7 Dec** — Cian Dorr and Claude Opus 5.5 (Anthropic), discussion of 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-and-everything-entails-its-nd-necessity-imply-necessary-truths-are-nd-necessary.yaml</code></p>
