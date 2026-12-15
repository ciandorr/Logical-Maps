import Classicism.Results.Records.L4

/-!
# Finitude at every tuple of types from Finitude at single types (R2, 12 December 2026)

`finitude_of_finitude_props`: Finitude at the type `σ → t` of properties gives Finitude at `σ`, the
haecceities `λy. y = x` being an injection of `σ` into its properties (`finiteRel_of_image`). Its
list form, vectorized along `σ ↦ σs`, has the premise at the single type `σs ⇒* t` of relations and
the conclusion at the tuple `σs`, so Finitude at every single closed type entails Finitude at every
tuple of closed types (`finitude_of_finitude_props.listEntails`): the map's principle is the list
form.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.R2Finite
open Classicism.P

/-- Finitude at the type of properties of `σ` gives Finitude at `σ`: the haecceities inject `σ`
into its properties. -/
theorem finitude_of_finitude_props {σ : Type} [Ty σ] : Finitude (σ → Prop) → Finitude σ := fun h =>
  finiteRel_of_image (fun x : σ => fun y : σ => y = x) (fun _ => True)
    (finiteRel_subset _ _ h fun _ _ => trivial)
    (fun x _ _ _ e => (congrFun e x).mp rfl)

/-- `Proofs.finitude_no_possible_real`, restated so that its derivation can be used upstream of
`Map.lean` (the one in `MapL4Analysis.lean` is downstream of the map's arguments): under Finitude
at the type of the numbers counted at `σ`, there could be no real number structure at `σ`. -/
theorem finitude_no_possible_real_r2 {σ : Type} [Ty σ] : Finitude ((σ → Prop) → Prop) →
    ¬ ◇ (∃ (N : σ → Prop) (z : σ) (S : σ → σ → Prop) (X : σ → Prop) (E : σ → σ → Prop),
      Anal.Real σ N z S X E) := fun h =>
  not_dia_of_box_not _ (modal_K _ _ (nec% (Proofs.finitude_no_real (σ := σ))) (Proofs.finitude_box h))

end Classicism.R2Finite

#classicism_derive Classicism.R2Finite.finitude_of_finitude_props
#classicism_entails Classicism.R2Finite.finitude_of_finitude_props
#classicism_derive Classicism.R2Finite.finitude_no_possible_real_r2
