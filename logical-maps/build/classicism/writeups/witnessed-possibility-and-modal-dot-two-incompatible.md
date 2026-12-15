# Witnessed Possibility ∧ .2 ⇒ ⊥

<p class='cert'>Result — Source: Misc.; produced by Cian Dorr (the argument, for a type-t constant), written out for a constant of any relational type by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.</p>

## Premises

- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **.2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Let $c$ be a constant of $\Sigma$ of some relational type $\tau\ne e$, which the signature assumption in Background supplies, and write $p:=(c=\top_\tau)$. The pure formulas $\Box(x=\top_\tau)$ and $\Box(x\ne\top_\tau)$, with only $x^\tau$ free, have C-provable existential closures, witnessed by $\top_\tau$ (necessitation of $\top_\tau=\top_\tau$) and by $\bot_\tau$ (necessitation of the theorem $\bot_\tau\ne\top_\tau$). Witnessed Possibility therefore gives $\Diamond\Box p$ and $\Diamond\Box\neg p$. The convergence form of .2 at $p$ says $\neg(\Diamond\Box p\land\Diamond\Box\neg p)$. (Equivalently, .2 turns $\Diamond\Box p$ into $\Box\Diamond p$, which, by K, cannot hold together with $\Diamond\Box\neg p$.)

## Notes

The argument uses .2 at the single proposition $c=\top_\tau$, and of Witnessed Possibility only the two instances above with one constant, so it holds for every signature allowed on the map: one constant of any type $\tau\ne e$ suffices, with no assumption about its interpretation. When $\tau=t$ one may take $p:=c$ itself, with the pure formulas $\Box x$ and $\Box\neg x$ (Cian Dorr's form of the argument). The signature assumption is needed: for a signature with only constants of type $e$, a one-world model with a single individual satisfies Witnessed Possibility (every instance is $\exists x\,P\to P[a/x]$ with $a$ the only individual) and .2. Through [[logical-necessity-r-implies-witnessed-possibility-r]] it refutes .2 together with Logical Necessity, and through [[modal-dot-three-implies-modal-dot-two]] it refutes .3. McKinsey and Grz are not refuted in the same way: the argument needs a proposition that could be settled both ways, which .2 forbids, while McKinsey and Grz only ask that propositions could be settled; both are consistent with Witnessed Possibility on the map.

## Sources

- **Dorr 12 Dec** — Cian Dorr, the argument from Witnessed Possibility and .2 for a type-t constant, 12 December 2026; written out for a constant of any type $\tau\ne e$ by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/witnessed-possibility-and-modal-dot-two-incompatible.yaml</code></p>
