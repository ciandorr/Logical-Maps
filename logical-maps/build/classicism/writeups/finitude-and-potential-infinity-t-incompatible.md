# Finitude ∧ Potential Infinity (type t) ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_and_potential_infinity_t_incompatible`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Potential Infinity at $t$ is equivalent to $I^*_t$ ([[potential-infinity-forms]]): zero is not a successor and $\operatorname{Suc}_t$ is injective on $\mathbb N_t$. Finitude at the type $\nu_t=(t t)t$ of the numbers makes $\mathbb N_t$ finite ([[finite-subrelations-and-minimal-instances]]), and $\operatorname{Suc}_t$ would then be a bijection between $\mathbb N_t$ and the subproperty of successors, which omits $\mathbf 0$, contrary to Dedekind finiteness (the same lemma).

## Notes

So Finitude excludes even the possibility of ever more propositions: the numbers counted at $t$ are entities of a type that Finitude makes finite. Since the Axiom of Infinity and Possible Infinity at $t$ imply Potential Infinity at $t$, Finitude excludes them too, and □Finitude excludes Possible Infinity.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-and-potential-infinity-t-incompatible.yaml</code></p>
