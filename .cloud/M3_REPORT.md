# M3 report: Logical Necessity and Witnessed Possibility against the new modal principles

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026. Branch `cloud/m3-logical-necessity`.

## Recorded (two new results, no other files touched)

1. `results/witnessed-possibility-and-modal-dot-two-incompatible.yaml`: **Witnessed Possibility ∧ .2 ⇒ ⊥** (proved).
   Cian's argument, written out for a constant c of any type τ ≠ e: with p := (c = ⊤_τ), the pure formulas
   □(x = ⊤_τ) and □(x ≠ ⊤_τ) are witnessed by ⊤_τ and ⊥_τ, so WP gives ◇□p and ◇□¬p, against the convergence
   form of .2 at p. For τ = t, p := c with □x, □¬x (Cian's form). Range of Σ: every signature the map allows
   (one constant of any type τ ≠ e, nothing assumed about its interpretation). The signature assumption is
   needed: with only type-e constants, a one-world one-individual model satisfies WP and .2 (said in notes).
   Through recorded results it gives LN ∧ .2 ⇒ ⊥, and WP ∧ .3 ⇒ ⊥, LN ∧ .3 ⇒ ⊥, and the boxed forms.
   McKinsey and Grz: not refuted this way (they only need propositions to be possibly settled); WP ∧ McKinsey
   and WP ∧ Grz were already shown consistent on the map (e.g. coalesced-maximalist-root,
   ultraproduct-finite-binary-trees).
2. `results/arithmetic-necessitism-and-necessary-axiom-of-infinity-t-incompatible-with-finite-rigidity.yaml`:
   **Arithmetic Necessitism ∧ □Axiom of Infinity (t) ∧ Finite Rigidity ⇒ ⊥** (proved, original). □AxInf_t gives
   □I*_t (Background lemma), so AN makes ℕ_t rigid; Finite Rigidity makes it finite; but Suc_t is a bijection
   from ℕ_t onto ℕ_t − {0}, against Dedekind finiteness (Background lemma `finite-subrelations-and-minimal-instances`, part 2).
   Since LN ⇒ □AxInf_t, it gives LN ∧ FR ⇒ ¬AN (so also ¬□RC, ¬□CBC).

## The core questions

| Question | Answer |
| --- | --- |
| LN ∧ .2 ⇒ ⊥ | **proved** (via WP ∧ .2 ⇒ ⊥) |
| WP ∧ .2 ⇒ ⊥ (and .3) | **proved** |
| WP ∧ McKinsey, WP ∧ Grz | consistent (already on the map) |
| FI ∧ LN ⇒ ⊥, FR ∧ LN ⇒ ⊥ | **unresolved**. Every proved LN model on the map now fails FR (result 2 applies to all the `partial-embeddings-of-infinite-classes` and integer-stage LN models, which have AN). Any LN ∧ FR model must fail Arithmetic Necessitism: its numbers at t gain members at some accessible world (as at the root of `iterated-ultrafilter-fronts`, which however fails FR already). |
| FWR ∧ LN ⇒ Actuality | **unresolved**; also needs ¬AN in a countermodel. Known: LN ∧ FWR ⇒ ¬(Actuality ∧ BC) via BC ∧ Actuality ⇒ WRC ⇒ (with FWR) Finitude. |
| Grz ∧ LN ⇒ Actuality | **unresolved**; LN ∧ Grz has no model on the map (all LN models fail Grz and McKinsey by split-proposition arguments). LN does not directly refute them: LN fixes □P(c) only when ∀x P(x), so it can only force necessities about c that already hold of ⊤, and no proposition of the form f(c) with f pure is forced to be necessarily contingent. |

## Effect (lynchpins, `--background none`)

Open questions (≤ 2 premises): 57,833 before → 56,323 after result 1 → 56,245 after result 2
(1,588 settled; the question set also shrinks as smaller premise sets settle). Model verdicts only gained
failures (no losses, no model conflicts; validate OK). Notable: result 2 settles the former #1 automatic
conjecture, `partial-embeddings-of-infinite-classes-observations-untagged: ¬Finite Weak Inextensibility`,
and FR/FI/FWR/FWI failures in ~30 other models (all bounded/partial-injection, paired-stage, truncation-words
models). It gives no model of FWI, so it does not touch the off-limits FWI ⇒ Finitude conjecture; Relational
Choice ⇒ Transversal Choice is untouched. I did not add verdicts to any model file (the `*logical-necessity*`
model needed none: the engine derives its new failures).

## Nothing found wrong in existing records.

## Next steps

- For LN ∧ FR consistency: look for an LN model whose type-t numbers are non-rigid in the way of
  `iterated-ultrafilter-fronts` but whose rigid relations are all finite; the obstruction to watch is any
  infinite rigid relation (now in particular ℕ_t with AN).
- For LN ∧ Grz (and LN ∧ McKinsey): try a full-style LN model in which every reachable object has arrows into
  dead ends; note LN with NPC forbids any accessible world with no contingent proposition (the pure truth
  "some truth is contingent" is necessary), so dead ends in the strict sense are excluded, and McKinsey would
  have to hold through infinitely many arrows. A semantic argument of this kind might also lead to LN ⇒ ¬McKinsey
  with BF (type t), which is worth checking.
