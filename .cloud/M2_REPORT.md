# M2 report: Maximalism against Irrecoverability (and Grz)

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.

## Answers

| Question | Answer |
| --- | --- |
| Maximalism (pure) ∧ Irrecoverability ⇒ ⊥ | **Proved** (Cian's hunch). Recorded as `results/maximalist-distinctness-incompatible-with-irrecoverability.yaml`, with `writeups/maximalist-distinctness-incompatible-with-irrecoverability.md`. |
| Maximalism (signature Σ) ∧ Irrecoverability ⇒ ⊥ | Proved: the engine derives it via `distinctness-signature-r-implies-distinctness-schema-r`. |
| Maximalism (pure) ∧ Grz ⇒ ⊥ | Proved: the engine derives it via `grz-implies-irrecoverability`. |

## The proof, in brief

Write G(p) := p ∧ ∀q (q → □(¬p → □(p → ◇q))). Irrecoverability says that p → ◇G(p).

- s: no fixed-point-free involution of the individuals ("an odd number of individuals" when there are finitely many)
- Y: Axiom of Infinity (type e)
- t := s ∧ □(¬G(s) ∧ ¬Y)
- P := t ∨ (◇t ∧ ◇Y), which is closed and pure

**Lemma (C, using only T and 4).** □(P → ¬G(P)).
- At a t-world: ¬G(s) supplies a truth q and a path with ¬s, then s ∧ ¬◇q. The ¬s-world is ¬P, because □¬Y rules out ◇Y. The s-world inherits □(¬G(s) ∧ ¬Y) by 4, so it has t and hence P.
- At a world with ◇t ∧ ◇Y: use q := ◇Y and go through a t-world. There □□¬Y makes ◇Y irrecoverable.

**Consistency witnesses.**
- t holds at W_0 of `full-omega-chain-new-individuals`. W_k has k+1 individuals, so s holds at the even stages. ¬Y holds everywhere. ¬G(s) holds everywhere: at an even stage, the singleton of its identity is lost when s is lost and regained.
- Y holds in `full-henkin-infinite-base`.

**Conclusion.** Maximalism gives ◇t and ◇Y, so P is true. Then Irrecoverability gives ◇G(P), which contradicts the lemma.

Of Maximalism the proof uses only the possibility of two pure sentences, t and Y. The lemma also gives a fact in C alone: Irrecoverability ⊢ □¬t ∨ □¬Y.

The idea of the disjunct: a merely possible counterexample does not make the actual world a counterexample. Adding ◇t ∧ ◇Y to P brings the actual world into P. It works because inside the t-region ◇Y is lost for good. This mirrors how Irrecoverability fails at a coalesced-sum root, where the root's actual-world proposition can never be regained.

## Effect on the map (`--background none`)

- Open two-premise questions: 57 833 → 57 439 (394 settled).
- Open Core questions: 471 → 463.
- No model conflicts. The verdicts of the existing models are unchanged except for new derived failures of Irrecoverability (and of Grz in some) in the 39 maximalist models (coalesced definable/pinned roots, stone-terminal models, paired sites, and others).
- The result subsumes `maximalist-distinctness-incompatible-with-necessary-irrecoverability`.
- `validate` passes.

## Problems found in existing records

None.

## Next steps

- Lean was not attempted, as instructed. The proof is short modal reasoning plus two consistency facts, so it should be easy to formalize if wanted.
- Which other principles make t and Y both possible? Each one then refutes Irrecoverability by the same lemma.
