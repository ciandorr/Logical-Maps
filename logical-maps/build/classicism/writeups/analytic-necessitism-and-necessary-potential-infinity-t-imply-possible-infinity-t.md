# Analytic Necessitism ∧ □Potential Infinity (type t) ⇒ Possible Infinity (type t)

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by A second OpenAI Codex (GPT-6) researcher independently checked the finite-family induction and the modal scopes, 27 November 2026..</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.

## Conclusion

- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.

## Proof

We prove the stronger $\Box\Diamond\operatorname{AxInf}_t$. First, if there are only finitely many propositions, Actuality holds. By induction on $n$: for each property $X$ of propositions counted by $n$, some true proposition $q$ entails every true instance of $X$. For zero take $\top$. For a successor, remove an instance $a$ and apply the induction hypothesis to the rest; if $a$ is true, take $q\land a$, and otherwise $q$. Applied to the universal property, this gives Actuality. Now suppose that Possible Infinity at $t$ could fail, and take a world $w$ where it does. At $w$ there are only finitely many propositions, so Actuality holds there. So Actuality is possible, and Analytic Necessitism gives Arithmetic Necessitism ([[analytic-necessitism-and-transversal-imply-arithmetic-necessitism]], with possible Actuality giving possible Transversal). Necessary Potential Infinity at $t$ gives $\Box I^*_t$ ([[potential-infinity-forms]]), so the numbers at $t$ are rigid, and in particular necessarily weakly inextensible. So at $w$ Potential Infinity holds and the numbers are weakly inextensible, and Goodsell's argument ([[potential-infinity-and-possible-infinity]]) gives Possible Infinity at $w$, a contradiction.

## Notes

The model [[increasing-hyperfinite-stages]] separates necessary Potential Infinity from Possible Infinity in C alone. More generally, in any model of Analytic Necessitism where Arithmetic Necessitism fails, $\Box\operatorname{AxInf}_t$ holds: if there could be only finitely many propositions, Actuality would be possible.

## Sources

- **Kodsi and Codex, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, applying finite conjunctions at an accessible point to the possible-Actuality criterion for Arithmetic Necessitism.
- **Goodsell, 24–25 Nov** — Zachary Goodsell's implication from Potential Infinity with weakly inextensible numbers to Possible Infinity at propositional type.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-and-necessary-potential-infinity-t-imply-possible-infinity-t.yaml</code></p>
