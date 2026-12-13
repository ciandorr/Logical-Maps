# Second-Order Analytic Necessitism ⇒ Analytic Necessitism

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.second_order_analytic_necessitism_implies_analytic_necessitism`; produced by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 23 October 2026; recorded by Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 23 October 2026.</p>

## Premises

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.

## Conclusion

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.

## Proof

An instance of Second-Order Analytic Necessitism at $\sigma$ (for any $n$) asserts, under the same antecedent, a rigid real number structure $\mathfrak R$ with $\Box\operatorname{Real}_\sigma(\mathfrak R)$ together with represented powers; dropping the powers gives the instance of Analytic Necessitism at $\sigma$.

## Revisions

- **2026-12-06** (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr) — (minor) Lean proof connected, with the principles' new Lean definitions (Certified/Analysis.lean).

## Sources

- **Claude Fable 5.1 23 Oct** — Immediate from the definitions; recorded 23 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/second-order-analytic-necessitism-implies-analytic-necessitism.yaml</code></p>
