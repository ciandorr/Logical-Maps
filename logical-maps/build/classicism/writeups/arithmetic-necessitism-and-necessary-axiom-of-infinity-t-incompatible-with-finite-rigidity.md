# Arithmetic Necessitism ∧ □Axiom of Infinity (type t) ∧ Finite Rigidity ⇒ ⊥

<p class='cert'>Result — Source: Misc.; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.</p>

## Premises

- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **⊥.** These premises cannot all hold together.

## Proof

By [[necessary-infinity-injective-successor]], □Axiom of Infinity (type $t$) gives $\Box I^*_t$, so Arithmetic Necessitism at $\sigma=t$ makes $\mathbb N_t$ rigid, and Finite Rigidity (at the type $\nu_t\to t$) makes it [[finite-relations|finite]]. By the T instance of $\Box I^*_t$, $I^*_t$ holds: $\operatorname{Suc}_t$ is injective on $\mathbb N_t$ and $\mathbf 0_t$ is not a successor. So the relation $\lambda m\,m'\, .\,m'=\operatorname{Suc}_t m$ is a bijection from $\mathbb N_t$ onto its subproperty $\lambda n\, .\,\mathbb N_t n\land n\ne\mathbf 0_t$, which omits the instance $\mathbf 0_t$ (successors of finite cardinalities are finite cardinalities). This contradicts Dedekind finiteness, part 2 of [[finite-subrelations-and-minimal-instances]].

## Notes

The same argument works at any type $\sigma$ with □Axiom of Infinity at $\sigma$ in place of type $t$. Since Logical Necessity gives □Axiom of Infinity (type $t$) (through Witnessed Possibility and No Pure Contingency), it shows that Logical Necessity and Finite Rigidity together refute Arithmetic Necessitism, and with it □Rigid Comprehension and □Countable Boolean Completeness, which imply it. So a model of Logical Necessity and Finite Rigidity, if there is one, must have numbers at type $t$ that gain members at some accessible world, as at the root of [[iterated-ultrafilter-fronts]].

## Sources

- **Claude 12 Dec** — Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, original proof of 12 December 2026, from the lemmas [[necessary-infinity-injective-successor]] and [[finite-subrelations-and-minimal-instances]] of Background.

<p class='cert'>Record: <code>topics/classicism/results/arithmetic-necessitism-and-necessary-axiom-of-infinity-t-incompatible-with-finite-rigidity.yaml</code></p>
