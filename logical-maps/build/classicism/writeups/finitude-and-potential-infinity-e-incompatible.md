# Finitude ∧ Potential Infinity (type e) ⇒ ⊥

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.finitude_and_potential_infinity_e_incompatible`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

Potential Infinity at $e$ is equivalent to $I^*_e$ ([[potential-infinity-forms]]): zero is not a successor and $\operatorname{Suc}_e$ is injective on $\mathbb N_e$. Finitude at the type $\nu_e=(e t)t$ of the numbers makes $\mathbb N_e$ finite ([[finite-subrelations-and-minimal-instances]]), and $\operatorname{Suc}_e$ would then be a bijection between $\mathbb N_e$ and the subproperty of successors, which omits $\mathbf 0$, contrary to Dedekind finiteness (the same lemma).

## Notes

So Finitude excludes even the possibility of ever more individuals: the numbers counted at $e$ are entities of a type that Finitude makes finite. Since the Axiom of Infinity and Possible Infinity at $e$ imply Potential Infinity at $e$, Finitude excludes them too, and □Finitude excludes Possible Infinity.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-and-potential-infinity-e-incompatible.yaml</code></p>
