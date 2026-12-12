import Classicism.MapArguments
import Classicism.MapModels

/-!
# Generated certificates: models' verdicts from the map's arguments

Written by `pmap lean classicism` from the YAML records. **Do not edit.**

Each verdict a general argument gives a model on the map, certified by applying the
argument's certificate (`MapArguments.lean`) to the model: to its proof of being a model,
and its proofs of the conditions the argument requires (its record's `lean.meets`, or its
group's). A group's generated variant with its member's model (differing only in how `Σ`
is interpreted) gets them the same way, and its member's own verdicts on the principles
not relative to `Σ`, by the member's certificates.
-/

namespace Classicism.Map.Models
open Classicism

/-- `full-henkin-singleton-base`: Extensionality holds, by `henkin`'s argument `extensionality`. -/
theorem full_henkin_singleton_base.extensionality_r : Statements.Models.full_henkin_singleton_base.extensionality_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.henkin.extensionality.extensionality_r (Unit) ⟩

/-- `full-henkin-singleton-base`: Functional Choice holds, by `henkin`'s argument `functional-choice`. -/
theorem full_henkin_singleton_base.functional_choice_r : Statements.Models.full_henkin_singleton_base.functional_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.henkin.functional_choice.functional_choice_r (Unit) ⟩

/-- `full-henkin-singleton-base`: Infinity Schema (type e) fails, by `henkin`'s argument `finitely-many-individuals`. -/
theorem full_henkin_singleton_base.infinity_e : Statements.Models.full_henkin_singleton_base.infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.henkin.finitely_many_individuals.infinity_e (Unit) (Classicism.Meta.Intensional.Henkin.unit_finitelyMany)⟩

/-- `full-henkin-singleton-base`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_henkin_singleton_base.axiom_of_infinity_e : Statements.Models.full_henkin_singleton_base.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit)) (Classicism.Meta.Intensional.Henkin.oneIndividual Unit)⟩

/-- `full-henkin-singleton-base`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_henkin_singleton_base.possible_infinity_e : Statements.Models.full_henkin_singleton_base.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit)) (Classicism.Meta.Intensional.Henkin.oneIndividual Unit)⟩

/-- `full-henkin-singleton-base`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_henkin_singleton_base.potential_infinity_e : Statements.Models.full_henkin_singleton_base.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit)) (Classicism.Meta.Intensional.Henkin.oneIndividual Unit)⟩

/-- `full-henkin-singleton-base`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_henkin_singleton_base.transversal_choice_r : Statements.Models.full_henkin_singleton_base.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Unit), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit)) (Classicism.Meta.Intensional.Henkin.extFull (Unit))⟩

/-- `full-henkin-singleton-base`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_henkin_singleton_base.independence_signature_r : Statements.Models.full_henkin_singleton_base.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (Unit)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Unit)) (Classicism.Meta.Intensional.Henkin.isModel (Unit))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (Unit))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.Henkin.isModel (Unit)))⟩

/-- `full-henkin-infinite-base`: Extensionality holds, by `henkin`'s argument `extensionality`. -/
theorem full_henkin_infinite_base.extensionality_r : Statements.Models.full_henkin_infinite_base.extensionality_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.henkin.extensionality.extensionality_r (ℕ) ⟩

/-- `full-henkin-infinite-base`: Functional Choice holds, by `henkin`'s argument `functional-choice`. -/
theorem full_henkin_infinite_base.functional_choice_r : Statements.Models.full_henkin_infinite_base.functional_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.henkin.functional_choice.functional_choice_r (ℕ) ⟩

/-- `full-henkin-infinite-base`: Axiom of Infinity (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem full_henkin_infinite_base.axiom_of_infinity_e : Statements.Models.full_henkin_infinite_base.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.infinitely_many_individuals.axiom_of_infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ)) (Classicism.Meta.Intensional.Henkin.infinitelyManyIndividuals ℕ)⟩

/-- `full-henkin-infinite-base`: Infinity Schema (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem full_henkin_infinite_base.infinity_e : Statements.Models.full_henkin_infinite_base.infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.infinitely_many_individuals.infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ)) (Classicism.Meta.Intensional.Henkin.infinitelyManyIndividuals ℕ)⟩

/-- `full-henkin-infinite-base`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem full_henkin_infinite_base.necessary_axiom_of_infinity_e : Statements.Models.full_henkin_infinite_base.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.finiteExtensionPropertiesEverywhere (ℕ)) (Classicism.Meta.Intensional.Henkin.nat_infinitelyManyIndividualsEverywhere)⟩

/-- `full-henkin-infinite-base`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_henkin_infinite_base.transversal_choice_r : Statements.Models.full_henkin_infinite_base.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ))⟩

/-- `full-henkin-infinite-base`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_henkin_infinite_base.independence_signature_r : Statements.Models.full_henkin_infinite_base.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (ℕ)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (ℕ))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.Henkin.isModel (ℕ)))⟩

/-- `full-henkin-infinite-base-sigma-independent`: Extensionality holds, by `henkin`'s argument `extensionality`. -/
theorem full_henkin_infinite_base_sigma_independent.extensionality_r : Statements.Models.full_henkin_infinite_base_sigma_independent.extensionality_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.henkin.extensionality.extensionality_r (ℕ) ⟩

/-- `full-henkin-infinite-base-sigma-independent`: Functional Choice holds, by `henkin`'s argument `functional-choice`. -/
theorem full_henkin_infinite_base_sigma_independent.functional_choice_r : Statements.Models.full_henkin_infinite_base_sigma_independent.functional_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.henkin.functional_choice.functional_choice_r (ℕ) ⟩

/-- `full-henkin-infinite-base-sigma-independent`: Axiom of Infinity (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem full_henkin_infinite_base_sigma_independent.axiom_of_infinity_e : Statements.Models.full_henkin_infinite_base_sigma_independent.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.infinitely_many_individuals.axiom_of_infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ)) (Classicism.Meta.Intensional.Henkin.infinitelyManyIndividuals ℕ)⟩

/-- `full-henkin-infinite-base-sigma-independent`: Infinity Schema (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem full_henkin_infinite_base_sigma_independent.infinity_e : Statements.Models.full_henkin_infinite_base_sigma_independent.infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.infinitely_many_individuals.infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ)) (Classicism.Meta.Intensional.Henkin.infinitelyManyIndividuals ℕ)⟩

/-- `full-henkin-infinite-base-sigma-independent`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem full_henkin_infinite_base_sigma_independent.necessary_axiom_of_infinity_e : Statements.Models.full_henkin_infinite_base_sigma_independent.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.finiteExtensionPropertiesEverywhere (ℕ)) (Classicism.Meta.Intensional.Henkin.nat_infinitelyManyIndividualsEverywhere)⟩

/-- `full-henkin-infinite-base-sigma-independent`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_henkin_infinite_base_sigma_independent.transversal_choice_r : Statements.Models.full_henkin_infinite_base_sigma_independent.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (ℕ), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Henkin.model (ℕ)) (Classicism.Meta.Intensional.Henkin.isModel (ℕ)) (Classicism.Meta.Intensional.Henkin.extFull (ℕ))⟩

/-- `full-henkin-finite-base`: Extensionality holds, by `henkin`'s argument `extensionality`. -/
theorem full_henkin_finite_base.extensionality_r : Statements.Models.full_henkin_finite_base.extensionality_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.extensionality.extensionality_r (Fin 2) ⟩

/-- `full-henkin-finite-base`: Functional Choice holds, by `henkin`'s argument `functional-choice`. -/
theorem full_henkin_finite_base.functional_choice_r : Statements.Models.full_henkin_finite_base.functional_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.functional_choice.functional_choice_r (Fin 2) ⟩

/-- `full-henkin-finite-base`: Infinity Schema (type e) fails, by `henkin`'s argument `finitely-many-individuals`. -/
theorem full_henkin_finite_base.infinity_e : Statements.Models.full_henkin_finite_base.infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.finitely_many_individuals.infinity_e (Fin 2) (Classicism.Meta.Intensional.Henkin.fin_two_finitelyMany)⟩

/-- `full-henkin-finite-base`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_henkin_finite_base.transversal_choice_r : Statements.Models.full_henkin_finite_base.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2)) (Classicism.Meta.Intensional.Henkin.extFull (Fin 2))⟩

/-- `full-henkin-finite-base`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_henkin_finite_base.independence_signature_r : Statements.Models.full_henkin_finite_base.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (Fin 2)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Henkin.isModel (Fin 2))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.Henkin.isModel (Fin 2)))⟩

/-- `full-henkin-finite-base-sigma-independent`: Extensionality holds, by `henkin`'s argument `extensionality`. -/
theorem full_henkin_finite_base_sigma_independent.extensionality_r : Statements.Models.full_henkin_finite_base_sigma_independent.extensionality_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.extensionality.extensionality_r (Fin 2) ⟩

/-- `full-henkin-finite-base-sigma-independent`: Functional Choice holds, by `henkin`'s argument `functional-choice`. -/
theorem full_henkin_finite_base_sigma_independent.functional_choice_r : Statements.Models.full_henkin_finite_base_sigma_independent.functional_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.functional_choice.functional_choice_r (Fin 2) ⟩

/-- `full-henkin-finite-base-sigma-independent`: Infinity Schema (type e) fails, by `henkin`'s argument `finitely-many-individuals`. -/
theorem full_henkin_finite_base_sigma_independent.infinity_e : Statements.Models.full_henkin_finite_base_sigma_independent.infinity_e :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.henkin.finitely_many_individuals.infinity_e (Fin 2) (Classicism.Meta.Intensional.Henkin.fin_two_finitelyMany)⟩

/-- `full-henkin-finite-base-sigma-independent`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_henkin_finite_base_sigma_independent.transversal_choice_r : Statements.Models.full_henkin_finite_base_sigma_independent.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Henkin.isModel (Fin 2), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Henkin.model (Fin 2)) (Classicism.Meta.Intensional.Henkin.isModel (Fin 2)) (Classicism.Meta.Intensional.Henkin.extFull (Fin 2))⟩

/-- `full-idempotent-monoid`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_idempotent_monoid.modal_dot_three : Statements.Models.full_idempotent_monoid.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.comparable)⟩

/-- `full-idempotent-monoid`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_idempotent_monoid.necessary_modal_dot_three : Statements.Models.full_idempotent_monoid.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.comparable_everywhere)⟩

/-- `full-idempotent-monoid`: McKinsey holds, by the argument `dead-end-mckinsey`. -/
theorem full_idempotent_monoid.mckinsey : Statements.Models.full_idempotent_monoid.mckinsey :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.dead_end)⟩

/-- `full-idempotent-monoid`: □McKinsey holds, by the argument `dead-end-necessary-mckinsey`. -/
theorem full_idempotent_monoid.necessary_mckinsey : Statements.Models.full_idempotent_monoid.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.dead_end_everywhere)⟩

/-- `full-idempotent-monoid`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_idempotent_monoid.modal_dot_two : Statements.Models.full_idempotent_monoid.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.directed)⟩

/-- `full-idempotent-monoid`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_idempotent_monoid.necessary_modal_dot_two : Statements.Models.full_idempotent_monoid.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.directed_everywhere)⟩

/-- `full-idempotent-monoid`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_idempotent_monoid.possible_infinity_t : Statements.Models.full_idempotent_monoid.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.mset_finitely_many_everywhere Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_idempotent_monoid.infinity_t : Statements.Models.full_idempotent_monoid.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_idempotent_monoid.axiom_of_infinity_t : Statements.Models.full_idempotent_monoid.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_idempotent_monoid.necessary_atomicity_r : Statements.Models.full_idempotent_monoid.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_idempotent_monoid.necessary_rigid_comprehension_r : Statements.Models.full_idempotent_monoid.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_idempotent_monoid.necessary_intensional_choice_r : Statements.Models.full_idempotent_monoid.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_idempotent_monoid.truths_are_nd_necessary : Statements.Models.full_idempotent_monoid.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.full_idempotent_monoid.actual_world_isolated)⟩

/-- `full-idempotent-monoid`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_idempotent_monoid.necessary_relational_choice_r : Statements.Models.full_idempotent_monoid.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_idempotent_monoid.necessary_transversal_choice_r : Statements.Models.full_idempotent_monoid.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_idempotent_monoid.no_pure_contingency_r : Statements.Models.full_idempotent_monoid.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-idempotent-monoid`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_idempotent_monoid.strong_atomicity_t : Statements.Models.full_idempotent_monoid.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.idem_nonepic)⟩

/-- `full-idempotent-monoid`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_idempotent_monoid.fregean_axiom : Statements.Models.full_idempotent_monoid.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.mset_nonidentity Classicism.Meta.Intensional.Idem.k Classicism.Meta.Intensional.Idem.k_ne_one)⟩

/-- `full-idempotent-monoid`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid.infinity_e : Statements.Models.full_idempotent_monoid.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid.axiom_of_infinity_e : Statements.Models.full_idempotent_monoid.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid.possible_infinity_e : Statements.Models.full_idempotent_monoid.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_idempotent_monoid.potential_infinity_e : Statements.Models.full_idempotent_monoid.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_idempotent_monoid.relational_choice_r : Statements.Models.full_idempotent_monoid.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_idempotent_monoid.rigid_power_r : Statements.Models.full_idempotent_monoid.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_idempotent_monoid.necessary_rigid_power_r : Statements.Models.full_idempotent_monoid.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_idempotent_monoid.transversal_choice_r : Statements.Models.full_idempotent_monoid.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_idempotent_monoid.distinctness_necessary_t : Statements.Models.full_idempotent_monoid.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.full_idempotent_monoid.unretracted)⟩

/-- `full-idempotent-monoid`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_idempotent_monoid.independence_signature_r : Statements.Models.full_idempotent_monoid.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem full_idempotent_monoid.no_contingency_signature_r : Statements.Models.full_idempotent_monoid.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.full_idempotent_monoid.no_pure_contingency_r).2))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_idempotent_monoid_sigma_true_atom.modal_dot_three : Statements.Models.full_idempotent_monoid_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.comparable)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_three : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.comparable_everywhere)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: McKinsey holds, by the argument `dead-end-mckinsey`. -/
theorem full_idempotent_monoid_sigma_true_atom.mckinsey : Statements.Models.full_idempotent_monoid_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.dead_end)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □McKinsey holds, by the argument `dead-end-necessary-mckinsey`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_mckinsey : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.dead_end_everywhere)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_idempotent_monoid_sigma_true_atom.modal_dot_two : Statements.Models.full_idempotent_monoid_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.directed)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_two : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Idem.directed_everywhere)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_idempotent_monoid_sigma_true_atom.possible_infinity_t : Statements.Models.full_idempotent_monoid_sigma_true_atom.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.mset_finitely_many_everywhere Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_idempotent_monoid_sigma_true_atom.infinity_t : Statements.Models.full_idempotent_monoid_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_idempotent_monoid_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_idempotent_monoid_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.full_idempotent_monoid.actual_world_isolated)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_idempotent_monoid_sigma_true_atom.no_pure_contingency_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_idempotent_monoid_sigma_true_atom.strong_atomicity_t : Statements.Models.full_idempotent_monoid_sigma_true_atom.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.idem_nonepic)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_idempotent_monoid_sigma_true_atom.fregean_axiom : Statements.Models.full_idempotent_monoid_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.FullActionModels.mset_nonidentity Classicism.Meta.Intensional.Idem.k Classicism.Meta.Intensional.Idem.k_ne_one)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid_sigma_true_atom.infinity_e : Statements.Models.full_idempotent_monoid_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_idempotent_monoid_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_idempotent_monoid_sigma_true_atom.possible_infinity_e : Statements.Models.full_idempotent_monoid_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_idempotent_monoid_sigma_true_atom.potential_infinity_e : Statements.Models.full_idempotent_monoid_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_idempotent_monoid_sigma_true_atom.relational_choice_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem)⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_idempotent_monoid_sigma_true_atom.rigid_power_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_idempotent_monoid_sigma_true_atom.necessary_rigid_power_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_idempotent_monoid_sigma_true_atom.transversal_choice_r : Statements.Models.full_idempotent_monoid_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem))⟩

/-- `full-idempotent-monoid-sigma-true-atom`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_idempotent_monoid_sigma_true_atom.distinctness_necessary_t : Statements.Models.full_idempotent_monoid_sigma_true_atom.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Idem) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Idem) (Classicism.Map.Meets.full_idempotent_monoid.unretracted)⟩

/-- `full-involution-group`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_involution_group.gallin_extensional_comprehension_r : Statements.Models.full_involution_group.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_coherent Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_involution_group.possible_infinity_t : Statements.Models.full_involution_group.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_finitely_many_everywhere Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group.infinity_t : Statements.Models.full_involution_group.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group.axiom_of_infinity_t : Statements.Models.full_involution_group.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_involution_group.necessary_atomicity_r : Statements.Models.full_involution_group.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_involution_group.necessary_barcan_r : Statements.Models.full_involution_group.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_epic Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_involution_group.necessary_rigid_comprehension_r : Statements.Models.full_involution_group.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_involution_group.necessary_intensional_choice_r : Statements.Models.full_involution_group.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_involution_group.necessary_distinctness_necessary_r : Statements.Models.full_involution_group.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_invertible Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_involution_group.truths_are_nd_necessary : Statements.Models.full_involution_group.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_returning Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group.necessary_relational_choice_r : Statements.Models.full_involution_group.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group.necessary_transversal_choice_r : Statements.Models.full_involution_group.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_involution_group.no_pure_contingency_r : Statements.Models.full_involution_group.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-involution-group`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_involution_group.fregean_axiom : Statements.Models.full_involution_group.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_nonidentity Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group.infinity_e : Statements.Models.full_involution_group.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group.axiom_of_infinity_e : Statements.Models.full_involution_group.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group.possible_infinity_e : Statements.Models.full_involution_group.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_involution_group.potential_infinity_e : Statements.Models.full_involution_group.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_involution_group.relational_choice_r : Statements.Models.full_involution_group.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group.rigid_power_r : Statements.Models.full_involution_group.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group.necessary_rigid_power_r : Statements.Models.full_involution_group.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_involution_group.transversal_choice_r : Statements.Models.full_involution_group.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_involution_group.independence_signature_r : Statements.Models.full_involution_group.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem full_involution_group.no_contingency_signature_r : Statements.Models.full_involution_group.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.full_involution_group.no_pure_contingency_r).2))⟩

/-- `full-involution-group-sigma-true-atom`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_involution_group_sigma_true_atom.gallin_extensional_comprehension_r : Statements.Models.full_involution_group_sigma_true_atom.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_coherent Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_involution_group_sigma_true_atom.possible_infinity_t : Statements.Models.full_involution_group_sigma_true_atom.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_finitely_many_everywhere Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group_sigma_true_atom.infinity_t : Statements.Models.full_involution_group_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_involution_group_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_involution_group_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_involution_group_sigma_true_atom.necessary_barcan_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_epic Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_involution_group_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_involution_group_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-true-atom`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_involution_group_sigma_true_atom.necessary_distinctness_necessary_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_invertible Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_involution_group_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_involution_group_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_returning Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_involution_group_sigma_true_atom.no_pure_contingency_r : Statements.Models.full_involution_group_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-involution-group-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_involution_group_sigma_true_atom.fregean_axiom : Statements.Models.full_involution_group_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_nonidentity Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_true_atom.infinity_e : Statements.Models.full_involution_group_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_involution_group_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_true_atom.possible_infinity_e : Statements.Models.full_involution_group_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_involution_group_sigma_true_atom.potential_infinity_e : Statements.Models.full_involution_group_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_involution_group_sigma_true_atom.relational_choice_r : Statements.Models.full_involution_group_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-true-atom`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group_sigma_true_atom.rigid_power_r : Statements.Models.full_involution_group_sigma_true_atom.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-true-atom`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group_sigma_true_atom.necessary_rigid_power_r : Statements.Models.full_involution_group_sigma_true_atom.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_involution_group_sigma_true_atom.transversal_choice_r : Statements.Models.full_involution_group_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_involution_group_sigma_opposite_singletons.gallin_extensional_comprehension_r : Statements.Models.full_involution_group_sigma_opposite_singletons.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_coherent Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_involution_group_sigma_opposite_singletons.possible_infinity_t : Statements.Models.full_involution_group_sigma_opposite_singletons.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_finitely_many_everywhere Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group_sigma_opposite_singletons.infinity_t : Statements.Models.full_involution_group_sigma_opposite_singletons.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_involution_group_sigma_opposite_singletons.axiom_of_infinity_t : Statements.Models.full_involution_group_sigma_opposite_singletons.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_finitely_many_propositions Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_atomicity_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_barcan_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_epic Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_rigid_comprehension_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_intensional_choice_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_distinctness_necessary_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_invertible Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_involution_group_sigma_opposite_singletons.truths_are_nd_necessary : Statements.Models.full_involution_group_sigma_opposite_singletons.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.group_returning Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_relational_choice_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_transversal_choice_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_involution_group_sigma_opposite_singletons.no_pure_contingency_r : Statements.Models.full_involution_group_sigma_opposite_singletons.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_involution_group_sigma_opposite_singletons.fregean_axiom : Statements.Models.full_involution_group_sigma_opposite_singletons.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.FullActionModels.mset_nonidentity Classicism.Meta.Intensional.Invol.k Classicism.Meta.Intensional.Invol.k_ne_one)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_opposite_singletons.infinity_e : Statements.Models.full_involution_group_sigma_opposite_singletons.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_opposite_singletons.axiom_of_infinity_e : Statements.Models.full_involution_group_sigma_opposite_singletons.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_involution_group_sigma_opposite_singletons.possible_infinity_e : Statements.Models.full_involution_group_sigma_opposite_singletons.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_involution_group_sigma_opposite_singletons.potential_infinity_e : Statements.Models.full_involution_group_sigma_opposite_singletons.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_involution_group_sigma_opposite_singletons.relational_choice_r : Statements.Models.full_involution_group_sigma_opposite_singletons.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol)⟩

/-- `full-involution-group-sigma-opposite-singletons`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group_sigma_opposite_singletons.rigid_power_r : Statements.Models.full_involution_group_sigma_opposite_singletons.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_involution_group_sigma_opposite_singletons.necessary_rigid_power_r : Statements.Models.full_involution_group_sigma_opposite_singletons.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-involution-group-sigma-opposite-singletons`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_involution_group_sigma_opposite_singletons.transversal_choice_r : Statements.Models.full_involution_group_sigma_opposite_singletons.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.Invol) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.Invol))⟩

/-- `full-permutation-group-infinite-set`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_permutation_group_infinite_set.gallin_extensional_comprehension_r : Statements.Models.full_permutation_group_infinite_set.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_coherent (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_permutation_group_infinite_set.necessary_atomicity_r : Statements.Models.full_permutation_group_infinite_set.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_permutation_group_infinite_set.necessary_barcan_r : Statements.Models.full_permutation_group_infinite_set.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_epic (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_permutation_group_infinite_set.necessary_rigid_comprehension_r : Statements.Models.full_permutation_group_infinite_set.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set.axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set.infinity_t : Statements.Models.full_permutation_group_infinite_set.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_permutation_group_infinite_set.necessary_intensional_choice_r : Statements.Models.full_permutation_group_infinite_set.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_permutation_group_infinite_set.necessary_distinctness_necessary_r : Statements.Models.full_permutation_group_infinite_set.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_invertible (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_permutation_group_infinite_set.truths_are_nd_necessary : Statements.Models.full_permutation_group_infinite_set.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_returning)⟩

/-- `full-permutation-group-infinite-set`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_permutation_group_infinite_set.necessary_axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set.necessary_relational_choice_r : Statements.Models.full_permutation_group_infinite_set.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set.necessary_transversal_choice_r : Statements.Models.full_permutation_group_infinite_set.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_permutation_group_infinite_set.no_pure_contingency_r : Statements.Models.full_permutation_group_infinite_set.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-permutation-group-infinite-set`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_permutation_group_infinite_set.fregean_axiom : Statements.Models.full_permutation_group_infinite_set.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_nonidentity)⟩

/-- `full-permutation-group-infinite-set`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set.infinity_e : Statements.Models.full_permutation_group_infinite_set.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set.axiom_of_infinity_e : Statements.Models.full_permutation_group_infinite_set.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set.possible_infinity_e : Statements.Models.full_permutation_group_infinite_set.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_permutation_group_infinite_set.potential_infinity_e : Statements.Models.full_permutation_group_infinite_set.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_permutation_group_infinite_set.relational_choice_r : Statements.Models.full_permutation_group_infinite_set.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set.rigid_power_r : Statements.Models.full_permutation_group_infinite_set.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set.necessary_rigid_power_r : Statements.Models.full_permutation_group_infinite_set.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_permutation_group_infinite_set.transversal_choice_r : Statements.Models.full_permutation_group_infinite_set.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_permutation_group_infinite_set.independence_signature_r : Statements.Models.full_permutation_group_infinite_set.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem full_permutation_group_infinite_set.no_contingency_signature_r : Statements.Models.full_permutation_group_infinite_set.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.full_permutation_group_infinite_set.no_pure_contingency_r).2))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.gallin_extensional_comprehension_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_coherent (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_barcan_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_epic (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_distinctness_necessary_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_invertible (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_returning)⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.no_pure_contingency_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.fregean_axiom : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_nonidentity)⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.possible_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.potential_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.relational_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.rigid_power_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_power_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_permutation_group_infinite_set_sigma_true_atom.transversal_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.gallin_extensional_comprehension_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_coherent (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_atomicity_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_barcan_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_epic (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_comprehension_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_intensional_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □ND holds, by the argument `invertible-arrows`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_distinctness_necessary_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.invertible_arrows.necessary_distinctness_necessary_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.group_invertible (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_returning)⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_axiom_of_infinity_t : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_relational_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_transversal_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.no_pure_contingency_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.fregean_axiom : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.FullActionModels.perm_nonidentity)⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.possible_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.potential_infinity_e : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Map.Meets.mset_one_individual (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.relational_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.rigid_power_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_power_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-permutation-group-infinite-set-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_permutation_group_infinite_set_sigma_independent_pair.transversal_choice_r : Statements.Models.full_permutation_group_infinite_set_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.MSet.model_isModel (Equiv.Perm ℕ)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full (Equiv.Perm ℕ)))⟩

/-- `full-surjection-monoid`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_surjection_monoid.necessary_atomicity_r : Statements.Models.full_surjection_monoid.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_surjection_monoid.necessary_barcan_r : Statements.Models.full_surjection_monoid.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_epic)⟩

/-- `full-surjection-monoid`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_surjection_monoid.necessary_rigid_comprehension_r : Statements.Models.full_surjection_monoid.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid.axiom_of_infinity_t : Statements.Models.full_surjection_monoid.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid.infinity_t : Statements.Models.full_surjection_monoid.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_surjection_monoid.necessary_intensional_choice_r : Statements.Models.full_surjection_monoid.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_surjection_monoid.truths_are_nd_necessary : Statements.Models.full_surjection_monoid.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_returning)⟩

/-- `full-surjection-monoid`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_surjection_monoid.necessary_axiom_of_infinity_t : Statements.Models.full_surjection_monoid.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid.necessary_relational_choice_r : Statements.Models.full_surjection_monoid.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid.necessary_transversal_choice_r : Statements.Models.full_surjection_monoid.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_surjection_monoid.no_pure_contingency_r : Statements.Models.full_surjection_monoid.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-surjection-monoid`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_surjection_monoid.fregean_axiom : Statements.Models.full_surjection_monoid.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_nonidentity)⟩

/-- `full-surjection-monoid`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid.infinity_e : Statements.Models.full_surjection_monoid.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid.axiom_of_infinity_e : Statements.Models.full_surjection_monoid.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid.possible_infinity_e : Statements.Models.full_surjection_monoid.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_surjection_monoid.potential_infinity_e : Statements.Models.full_surjection_monoid.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_surjection_monoid.relational_choice_r : Statements.Models.full_surjection_monoid.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid.rigid_power_r : Statements.Models.full_surjection_monoid.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid.necessary_rigid_power_r : Statements.Models.full_surjection_monoid.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_surjection_monoid.transversal_choice_r : Statements.Models.full_surjection_monoid.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_surjection_monoid.modal_dot_two : Statements.Models.full_surjection_monoid.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_undirected)⟩

/-- `full-surjection-monoid`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_surjection_monoid.distinctness_necessary_t : Statements.Models.full_surjection_monoid.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_unretracted)⟩

/-- `full-surjection-monoid`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_surjection_monoid.independence_signature_r : Statements.Models.full_surjection_monoid.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem full_surjection_monoid.no_contingency_signature_r : Statements.Models.full_surjection_monoid.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.full_surjection_monoid.no_pure_contingency_r).2))⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_barcan_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_epic)⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_surjection_monoid_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid_sigma_true_atom.infinity_t : Statements.Models.full_surjection_monoid_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_surjection_monoid_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_surjection_monoid_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_returning)⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_axiom_of_infinity_t : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_surjection_monoid_sigma_true_atom.no_pure_contingency_r : Statements.Models.full_surjection_monoid_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_surjection_monoid_sigma_true_atom.fregean_axiom : Statements.Models.full_surjection_monoid_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_nonidentity)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_true_atom.infinity_e : Statements.Models.full_surjection_monoid_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_surjection_monoid_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_true_atom.possible_infinity_e : Statements.Models.full_surjection_monoid_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_surjection_monoid_sigma_true_atom.potential_infinity_e : Statements.Models.full_surjection_monoid_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_surjection_monoid_sigma_true_atom.relational_choice_r : Statements.Models.full_surjection_monoid_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-true-atom`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid_sigma_true_atom.rigid_power_r : Statements.Models.full_surjection_monoid_sigma_true_atom.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid_sigma_true_atom.necessary_rigid_power_r : Statements.Models.full_surjection_monoid_sigma_true_atom.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_surjection_monoid_sigma_true_atom.transversal_choice_r : Statements.Models.full_surjection_monoid_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-true-atom`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_surjection_monoid_sigma_true_atom.modal_dot_two : Statements.Models.full_surjection_monoid_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_undirected)⟩

/-- `full-surjection-monoid-sigma-true-atom`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_surjection_monoid_sigma_true_atom.distinctness_necessary_t : Statements.Models.full_surjection_monoid_sigma_true_atom.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_unretracted)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_atomicity_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_barcan_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_epic)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_rigid_comprehension_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_surjection_monoid_sigma_independent_pair.infinity_t : Statements.Models.full_surjection_monoid_sigma_independent_pair.infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)) (Classicism.Meta.Intensional.FullActionModels.mset_infinitely_many_propositions Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_intensional_choice_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_surjection_monoid_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.full_surjection_monoid_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_returning)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_axiom_of_infinity_t : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))) (Classicism.Meta.Intensional.MSet.infinitelyManyPropositionsEverywhere (Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_relational_choice_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_transversal_choice_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_surjection_monoid_sigma_independent_pair.no_pure_contingency_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_surjection_monoid_sigma_independent_pair.fregean_axiom : Statements.Models.full_surjection_monoid_sigma_independent_pair.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_nonidentity)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_independent_pair.infinity_e : Statements.Models.full_surjection_monoid_sigma_independent_pair.infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.full_surjection_monoid_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_surjection_monoid_sigma_independent_pair.possible_infinity_e : Statements.Models.full_surjection_monoid_sigma_independent_pair.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_surjection_monoid_sigma_independent_pair.potential_infinity_e : Statements.Models.full_surjection_monoid_sigma_independent_pair.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Map.Meets.mset_one_individual Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_surjection_monoid_sigma_independent_pair.relational_choice_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid_sigma_independent_pair.rigid_power_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_surjection_monoid_sigma_independent_pair.necessary_rigid_power_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_surjection_monoid_sigma_independent_pair.transversal_choice_r : Statements.Models.full_surjection_monoid_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj))⟩

/-- `full-surjection-monoid-sigma-independent-pair`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_surjection_monoid_sigma_independent_pair.modal_dot_two : Statements.Models.full_surjection_monoid_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_undirected)⟩

/-- `full-surjection-monoid-sigma-independent-pair`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_surjection_monoid_sigma_independent_pair.distinctness_necessary_t : Statements.Models.full_surjection_monoid_sigma_independent_pair.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.MSet.model Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_isModel Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.MSet.model_full Classicism.Meta.Intensional.FullActionModels.surj) (Classicism.Meta.Intensional.FullActionModels.surj_unretracted)⟩

/-- `full-two-object-chain`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_two_object_chain.modal_dot_three : Statements.Models.full_two_object_chain.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_comparable)⟩

/-- `full-two-object-chain`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_two_object_chain.necessary_modal_dot_three : Statements.Models.full_two_object_chain.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_comparable_everywhere)⟩

/-- `full-two-object-chain`: McKinsey holds, by the argument `dead-end-mckinsey`. -/
theorem full_two_object_chain.mckinsey : Statements.Models.full_two_object_chain.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_dead_end)⟩

/-- `full-two-object-chain`: □McKinsey holds, by the argument `dead-end-necessary-mckinsey`. -/
theorem full_two_object_chain.necessary_mckinsey : Statements.Models.full_two_object_chain.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_dead_end_everywhere)⟩

/-- `full-two-object-chain`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_chain.modal_dot_two : Statements.Models.full_two_object_chain.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_directed)⟩

/-- `full-two-object-chain`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_two_object_chain.necessary_modal_dot_two : Statements.Models.full_two_object_chain.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_directed_everywhere)⟩

/-- `full-two-object-chain`: B for pure sentences fails, by the argument `fewer-propositions-after`. -/
theorem full_two_object_chain.pure_b_r : Statements.Models.full_two_object_chain.pure_b_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.fewer_propositions_after.pure_b_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_fewer_propositions_after)⟩

/-- `full-two-object-chain`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_chain.possible_infinity_t : Statements.Models.full_two_object_chain.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_everywhere)⟩

/-- `full-two-object-chain`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_chain.infinity_t : Statements.Models.full_two_object_chain.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_propositions)⟩

/-- `full-two-object-chain`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_chain.axiom_of_infinity_t : Statements.Models.full_two_object_chain.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_propositions)⟩

/-- `full-two-object-chain`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_chain.necessary_atomicity_r : Statements.Models.full_two_object_chain.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_two_object_chain.necessary_barcan_r : Statements.Models.full_two_object_chain.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_epic)⟩

/-- `full-two-object-chain`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_chain.necessary_rigid_comprehension_r : Statements.Models.full_two_object_chain.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_chain.necessary_intensional_choice_r : Statements.Models.full_two_object_chain.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_two_object_chain.truths_are_nd_necessary : Statements.Models.full_two_object_chain.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_actual_world_isolated)⟩

/-- `full-two-object-chain`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_chain.necessary_relational_choice_r : Statements.Models.full_two_object_chain.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_chain.necessary_transversal_choice_r : Statements.Models.full_two_object_chain.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_chain.fregean_axiom : Statements.Models.full_two_object_chain.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_nonidentity)⟩

/-- `full-two-object-chain`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain.infinity_e : Statements.Models.full_two_object_chain.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain.axiom_of_infinity_e : Statements.Models.full_two_object_chain.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain.possible_infinity_e : Statements.Models.full_two_object_chain.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_chain.potential_infinity_e : Statements.Models.full_two_object_chain.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_chain.relational_choice_r : Statements.Models.full_two_object_chain.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_two_object_chain.rigid_power_r : Statements.Models.full_two_object_chain.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_two_object_chain.necessary_rigid_power_r : Statements.Models.full_two_object_chain.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_chain.transversal_choice_r : Statements.Models.full_two_object_chain.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_two_object_chain.distinctness_necessary_t : Statements.Models.full_two_object_chain.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_unretracted)⟩

/-- `full-two-object-chain`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_two_object_chain.independence_signature_r : Statements.Models.full_two_object_chain.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _))⟩

/-- `full-two-object-chain-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_two_object_chain_sigma_true_atom.modal_dot_three : Statements.Models.full_two_object_chain_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_comparable)⟩

/-- `full-two-object-chain-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_modal_dot_three : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_comparable_everywhere)⟩

/-- `full-two-object-chain-sigma-true-atom`: McKinsey holds, by the argument `dead-end-mckinsey`. -/
theorem full_two_object_chain_sigma_true_atom.mckinsey : Statements.Models.full_two_object_chain_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_dead_end)⟩

/-- `full-two-object-chain-sigma-true-atom`: □McKinsey holds, by the argument `dead-end-necessary-mckinsey`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_mckinsey : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_dead_end_everywhere)⟩

/-- `full-two-object-chain-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_chain_sigma_true_atom.modal_dot_two : Statements.Models.full_two_object_chain_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_directed)⟩

/-- `full-two-object-chain-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_modal_dot_two : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_directed_everywhere)⟩

/-- `full-two-object-chain-sigma-true-atom`: B for pure sentences fails, by the argument `fewer-propositions-after`. -/
theorem full_two_object_chain_sigma_true_atom.pure_b_r : Statements.Models.full_two_object_chain_sigma_true_atom.pure_b_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.fewer_propositions_after.pure_b_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_fewer_propositions_after)⟩

/-- `full-two-object-chain-sigma-true-atom`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_chain_sigma_true_atom.possible_infinity_t : Statements.Models.full_two_object_chain_sigma_true_atom.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_everywhere)⟩

/-- `full-two-object-chain-sigma-true-atom`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_chain_sigma_true_atom.infinity_t : Statements.Models.full_two_object_chain_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_propositions)⟩

/-- `full-two-object-chain-sigma-true-atom`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_chain_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_two_object_chain_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_finitely_many_propositions)⟩

/-- `full-two-object-chain-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain-sigma-true-atom`: □BF holds, by the argument `full-epic-barcan`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_barcan_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_barcan_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_epic)⟩

/-- `full-two-object-chain-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_two_object_chain_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_two_object_chain_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.chain_actual_world_isolated)⟩

/-- `full-two-object-chain-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_chain_sigma_true_atom.fregean_axiom : Statements.Models.full_two_object_chain_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_nonidentity)⟩

/-- `full-two-object-chain-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain_sigma_true_atom.infinity_e : Statements.Models.full_two_object_chain_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_two_object_chain_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_chain_sigma_true_atom.possible_infinity_e : Statements.Models.full_two_object_chain_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_chain_sigma_true_atom.potential_infinity_e : Statements.Models.full_two_object_chain_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-chain-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_chain_sigma_true_atom.relational_choice_r : Statements.Models.full_two_object_chain_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-chain-sigma-true-atom`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_two_object_chain_sigma_true_atom.rigid_power_r : Statements.Models.full_two_object_chain_sigma_true_atom.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_two_object_chain_sigma_true_atom.necessary_rigid_power_r : Statements.Models.full_two_object_chain_sigma_true_atom.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_chain_sigma_true_atom.transversal_choice_r : Statements.Models.full_two_object_chain_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-chain-sigma-true-atom`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_two_object_chain_sigma_true_atom.distinctness_necessary_t : Statements.Models.full_two_object_chain_sigma_true_atom.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.FullActionModels.chain) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.chain_unretracted)⟩

/-- `full-two-object-retract`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_two_object_retract.gallin_extensional_comprehension_r : Statements.Models.full_two_object_retract.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_coherent)⟩

/-- `full-two-object-retract`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_two_object_retract.modal_dot_three : Statements.Models.full_two_object_retract.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_comparable)⟩

/-- `full-two-object-retract`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_two_object_retract.necessary_modal_dot_three : Statements.Models.full_two_object_retract.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_comparable_everywhere)⟩

/-- `full-two-object-retract`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_retract.modal_dot_two : Statements.Models.full_two_object_retract.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_directed)⟩

/-- `full-two-object-retract`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_two_object_retract.necessary_modal_dot_two : Statements.Models.full_two_object_retract.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_directed_everywhere)⟩

/-- `full-two-object-retract`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_retract.possible_infinity_t : Statements.Models.full_two_object_retract.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_everywhere)⟩

/-- `full-two-object-retract`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_retract.infinity_t : Statements.Models.full_two_object_retract.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_propositions)⟩

/-- `full-two-object-retract`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_retract.axiom_of_infinity_t : Statements.Models.full_two_object_retract.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_propositions)⟩

/-- `full-two-object-retract`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_retract.necessary_atomicity_r : Statements.Models.full_two_object_retract.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_retract.necessary_rigid_comprehension_r : Statements.Models.full_two_object_retract.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_retract.necessary_intensional_choice_r : Statements.Models.full_two_object_retract.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_two_object_retract.truths_are_nd_necessary : Statements.Models.full_two_object_retract.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_returning)⟩

/-- `full-two-object-retract`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_retract.necessary_relational_choice_r : Statements.Models.full_two_object_retract.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_retract.necessary_transversal_choice_r : Statements.Models.full_two_object_retract.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_two_object_retract.strong_atomicity_t : Statements.Models.full_two_object_retract.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_nonepic)⟩

/-- `full-two-object-retract`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_retract.fregean_axiom : Statements.Models.full_two_object_retract.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_nonidentity)⟩

/-- `full-two-object-retract`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract.infinity_e : Statements.Models.full_two_object_retract.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract.axiom_of_infinity_e : Statements.Models.full_two_object_retract.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract.possible_infinity_e : Statements.Models.full_two_object_retract.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_retract.potential_infinity_e : Statements.Models.full_two_object_retract.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_retract.relational_choice_r : Statements.Models.full_two_object_retract.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract`: ND holds, by the argument `retractions`. -/
theorem full_two_object_retract.distinctness_necessary_r : Statements.Models.full_two_object_retract.distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.retractions.distinctness_necessary_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_retractions)⟩

/-- `full-two-object-retract`: McKinsey fails, by the argument `returning-worlds-mckinsey`. -/
theorem full_two_object_retract.mckinsey : Statements.Models.full_two_object_retract.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.returning_worlds_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_retractions) (Classicism.Meta.Intensional.FullActionModels.retract_nonidentity)⟩

/-- `full-two-object-retract`: Strong Actuality holds, by the argument `strong-actuality-unique-retractions`. -/
theorem full_two_object_retract.strong_actuality : Statements.Models.full_two_object_retract.strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.strong_actuality_unique_retractions.strong_actuality (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.identitySingletons _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)) (Classicism.Meta.Intensional.FullActionModels.retract_unique_retractions)⟩

/-- `full-two-object-retract`: □Strong Actuality holds, by the argument `strong-actuality-unique-retractions`. -/
theorem full_two_object_retract.necessary_strong_actuality : Statements.Models.full_two_object_retract.necessary_strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.strong_actuality_unique_retractions.necessary_strong_actuality (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.identitySingletons _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)) (Classicism.Meta.Intensional.FullActionModels.retract_unique_retractions)⟩

/-- `full-two-object-retract`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_retract.transversal_choice_r : Statements.Models.full_two_object_retract.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_two_object_retract.independence_signature_r : Statements.Models.full_two_object_retract.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _))⟩

/-- `full-two-object-retract-sigma-true-atom`: Gallin Extensional Comprehension holds, by the argument `coherent-retractions`. -/
theorem full_two_object_retract_sigma_true_atom.gallin_extensional_comprehension_r : Statements.Models.full_two_object_retract_sigma_true_atom.gallin_extensional_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.coherent_retractions.gallin_extensional_comprehension_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_coherent)⟩

/-- `full-two-object-retract-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem full_two_object_retract_sigma_true_atom.modal_dot_three : Statements.Models.full_two_object_retract_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_comparable)⟩

/-- `full-two-object-retract-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_modal_dot_three : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_comparable_everywhere)⟩

/-- `full-two-object-retract-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_retract_sigma_true_atom.modal_dot_two : Statements.Models.full_two_object_retract_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_directed)⟩

/-- `full-two-object-retract-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_modal_dot_two : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_directed_everywhere)⟩

/-- `full-two-object-retract-sigma-true-atom`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_retract_sigma_true_atom.possible_infinity_t : Statements.Models.full_two_object_retract_sigma_true_atom.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_everywhere)⟩

/-- `full-two-object-retract-sigma-true-atom`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_retract_sigma_true_atom.infinity_t : Statements.Models.full_two_object_retract_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_propositions)⟩

/-- `full-two-object-retract-sigma-true-atom`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_retract_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_two_object_retract_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_finitely_many_propositions)⟩

/-- `full-two-object-retract-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract-sigma-true-atom`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_two_object_retract_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_two_object_retract_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_returning)⟩

/-- `full-two-object-retract-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-retract-sigma-true-atom`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_two_object_retract_sigma_true_atom.strong_atomicity_t : Statements.Models.full_two_object_retract_sigma_true_atom.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_nonepic)⟩

/-- `full-two-object-retract-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_retract_sigma_true_atom.fregean_axiom : Statements.Models.full_two_object_retract_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_nonidentity)⟩

/-- `full-two-object-retract-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract_sigma_true_atom.infinity_e : Statements.Models.full_two_object_retract_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_two_object_retract_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_retract_sigma_true_atom.possible_infinity_e : Statements.Models.full_two_object_retract_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_retract_sigma_true_atom.potential_infinity_e : Statements.Models.full_two_object_retract_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-retract-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_retract_sigma_true_atom.relational_choice_r : Statements.Models.full_two_object_retract_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-retract-sigma-true-atom`: ND holds, by the argument `retractions`. -/
theorem full_two_object_retract_sigma_true_atom.distinctness_necessary_r : Statements.Models.full_two_object_retract_sigma_true_atom.distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.retractions.distinctness_necessary_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.retract_retractions)⟩

/-- `full-two-object-retract-sigma-true-atom`: McKinsey fails, by the argument `returning-worlds-mckinsey`. -/
theorem full_two_object_retract_sigma_true_atom.mckinsey : Statements.Models.full_two_object_retract_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.returning_worlds_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.retract_retractions) (Classicism.Meta.Intensional.FullActionModels.retract_nonidentity)⟩

/-- `full-two-object-retract-sigma-true-atom`: Strong Actuality holds, by the argument `strong-actuality-unique-retractions`. -/
theorem full_two_object_retract_sigma_true_atom.strong_actuality : Statements.Models.full_two_object_retract_sigma_true_atom.strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.strong_actuality_unique_retractions.strong_actuality (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.identitySingletons _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)) (Classicism.Meta.Intensional.FullActionModels.retract_unique_retractions)⟩

/-- `full-two-object-retract-sigma-true-atom`: □Strong Actuality holds, by the argument `strong-actuality-unique-retractions`. -/
theorem full_two_object_retract_sigma_true_atom.necessary_strong_actuality : Statements.Models.full_two_object_retract_sigma_true_atom.necessary_strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.strong_actuality_unique_retractions.necessary_strong_actuality (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.identitySingletons _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)) (Classicism.Meta.Intensional.FullActionModels.retract_unique_retractions)⟩

/-- `full-two-object-retract-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_retract_sigma_true_atom.transversal_choice_r : Statements.Models.full_two_object_retract_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.retract) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_double_retraction.modal_dot_two : Statements.Models.full_two_object_double_retraction.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_directed)⟩

/-- `full-two-object-double-retraction`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_double_retraction.possible_infinity_t : Statements.Models.full_two_object_double_retraction.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_everywhere)⟩

/-- `full-two-object-double-retraction`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_double_retraction.infinity_t : Statements.Models.full_two_object_double_retraction.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_propositions)⟩

/-- `full-two-object-double-retraction`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_double_retraction.axiom_of_infinity_t : Statements.Models.full_two_object_double_retraction.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_propositions)⟩

/-- `full-two-object-double-retraction`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_double_retraction.necessary_atomicity_r : Statements.Models.full_two_object_double_retraction.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_double_retraction.necessary_rigid_comprehension_r : Statements.Models.full_two_object_double_retraction.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_double_retraction.necessary_intensional_choice_r : Statements.Models.full_two_object_double_retraction.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_two_object_double_retraction.truths_are_nd_necessary : Statements.Models.full_two_object_double_retraction.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_returning)⟩

/-- `full-two-object-double-retraction`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_double_retraction.necessary_relational_choice_r : Statements.Models.full_two_object_double_retraction.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_double_retraction.necessary_transversal_choice_r : Statements.Models.full_two_object_double_retraction.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_two_object_double_retraction.strong_atomicity_t : Statements.Models.full_two_object_double_retraction.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonepic)⟩

/-- `full-two-object-double-retraction`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_double_retraction.fregean_axiom : Statements.Models.full_two_object_double_retraction.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonidentity)⟩

/-- `full-two-object-double-retraction`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction.infinity_e : Statements.Models.full_two_object_double_retraction.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction.axiom_of_infinity_e : Statements.Models.full_two_object_double_retraction.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction.possible_infinity_e : Statements.Models.full_two_object_double_retraction.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_double_retraction.potential_infinity_e : Statements.Models.full_two_object_double_retraction.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_double_retraction.relational_choice_r : Statements.Models.full_two_object_double_retraction.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction`: ND holds, by the argument `retractions`. -/
theorem full_two_object_double_retraction.distinctness_necessary_r : Statements.Models.full_two_object_double_retraction.distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.retractions.distinctness_necessary_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_retractions)⟩

/-- `full-two-object-double-retraction`: McKinsey fails, by the argument `returning-worlds-mckinsey`. -/
theorem full_two_object_double_retraction.mckinsey : Statements.Models.full_two_object_double_retraction.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.returning_worlds_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_retractions) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonidentity)⟩

/-- `full-two-object-double-retraction`: Strong Actuality fails, by the argument `separated-retractions-strong-actuality`. -/
theorem full_two_object_double_retraction.strong_actuality : Statements.Models.full_two_object_double_retraction.strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.separated_retractions_strong_actuality.strong_actuality (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_separated)⟩

/-- `full-two-object-double-retraction`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_double_retraction.transversal_choice_r : Statements.Models.full_two_object_double_retraction.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction`: □.2 fails, by the argument `undirected-necessary-dot-two`. -/
theorem full_two_object_double_retraction.necessary_modal_dot_two : Statements.Models.full_two_object_double_retraction.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_undirected_somewhere)⟩

/-- `full-two-object-double-retraction`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem full_two_object_double_retraction.independence_signature_r : Statements.Models.full_two_object_double_retraction.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _))⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem full_two_object_double_retraction_sigma_true_atom.modal_dot_two : Statements.Models.full_two_object_double_retraction_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_directed)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Possible Infinity (type t) fails, by the argument `finitely-many-propositions-everywhere`. -/
theorem full_two_object_double_retraction_sigma_true_atom.possible_infinity_t : Statements.Models.full_two_object_double_retraction_sigma_true_atom.possible_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions_everywhere.possible_infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_everywhere)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Infinity Schema (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_double_retraction_sigma_true_atom.infinity_t : Statements.Models.full_two_object_double_retraction_sigma_true_atom.infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_propositions)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Axiom of Infinity (type t) fails, by the argument `finitely-many-propositions`. -/
theorem full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_t : Statements.Models.full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.finitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_finitely_many_propositions)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_atomicity_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_rigid_comprehension_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_intensional_choice_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_two_object_double_retraction_sigma_true_atom.truths_are_nd_necessary : Statements.Models.full_two_object_double_retraction_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_returning)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_relational_choice_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_transversal_choice_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_two_object_double_retraction_sigma_true_atom.strong_atomicity_t : Statements.Models.full_two_object_double_retraction_sigma_true_atom.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonepic)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_two_object_double_retraction_sigma_true_atom.fregean_axiom : Statements.Models.full_two_object_double_retraction_sigma_true_atom.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonidentity)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction_sigma_true_atom.infinity_e : Statements.Models.full_two_object_double_retraction_sigma_true_atom.infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_e : Statements.Models.full_two_object_double_retraction_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_two_object_double_retraction_sigma_true_atom.possible_infinity_e : Statements.Models.full_two_object_double_retraction_sigma_true_atom.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_two_object_double_retraction_sigma_true_atom.potential_infinity_e : Statements.Models.full_two_object_double_retraction_sigma_true_atom.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_one_individual _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_two_object_double_retraction_sigma_true_atom.relational_choice_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: ND holds, by the argument `retractions`. -/
theorem full_two_object_double_retraction_sigma_true_atom.distinctness_necessary_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.distinctness_necessary_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.retractions.distinctness_necessary_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_retractions)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: McKinsey fails, by the argument `returning-worlds-mckinsey`. -/
theorem full_two_object_double_retraction_sigma_true_atom.mckinsey : Statements.Models.full_two_object_double_retraction_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.returning_worlds_mckinsey.mckinsey (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_retractions) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_nonidentity)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Strong Actuality fails, by the argument `separated-retractions-strong-actuality`. -/
theorem full_two_object_double_retraction_sigma_true_atom.strong_actuality : Statements.Models.full_two_object_double_retraction_sigma_true_atom.strong_actuality :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.separated_retractions_strong_actuality.strong_actuality (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_separated)⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_two_object_double_retraction_sigma_true_atom.transversal_choice_r : Statements.Models.full_two_object_double_retraction_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.FullActionModels.unitModel_full _))⟩

/-- `full-two-object-double-retraction-sigma-true-atom`: □.2 fails, by the argument `undirected-necessary-dot-two`. -/
theorem full_two_object_double_retraction_sigma_true_atom.necessary_modal_dot_two : Statements.Models.full_two_object_double_retraction_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _, Classicism.Map.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.FullActionModels.doubleRetraction) (Classicism.Meta.Intensional.FullActionModels.unitModel_isModel _) (Classicism.Meta.Intensional.FullActionModels.unitModel_full _) (Classicism.Meta.Intensional.FullActionModels.doubleRetraction_undirected_somewhere)⟩

/-- `full-free-monoid-glued-constants`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_free_monoid_glued_constants.necessary_atomicity_r : Statements.Models.full_free_monoid_glued_constants.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))⟩

/-- `full-free-monoid-glued-constants`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_free_monoid_glued_constants.necessary_rigid_comprehension_r : Statements.Models.full_free_monoid_glued_constants.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))⟩

/-- `full-free-monoid-glued-constants`: .3 fails, by the argument `incomparable-dot-three`. -/
theorem full_free_monoid_glued_constants.modal_dot_three : Statements.Models.full_free_monoid_glued_constants.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.incomparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_incomparable)⟩

/-- `full-free-monoid-glued-constants`: □.3 fails, by the argument `incomparable-necessary-dot-three`. -/
theorem full_free_monoid_glued_constants.necessary_modal_dot_three : Statements.Models.full_free_monoid_glued_constants.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.incomparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_incomparable_somewhere)⟩

/-- `full-free-monoid-glued-constants`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_monoid_glued_constants.axiom_of_infinity_t : Statements.Models.full_free_monoid_glued_constants.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_infinitely_many_propositions)⟩

/-- `full-free-monoid-glued-constants`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_monoid_glued_constants.infinity_t : Statements.Models.full_free_monoid_glued_constants.infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_infinitely_many_propositions)⟩

/-- `full-free-monoid-glued-constants`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_free_monoid_glued_constants.necessary_intensional_choice_r : Statements.Models.full_free_monoid_glued_constants.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))⟩

/-- `full-free-monoid-glued-constants`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_free_monoid_glued_constants.truths_are_nd_necessary : Statements.Models.full_free_monoid_glued_constants.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_actual_world_isolated)⟩

/-- `full-free-monoid-glued-constants`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem full_free_monoid_glued_constants.necessary_axiom_of_infinity_e : Statements.Models.full_free_monoid_glued_constants.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_infinitely_many_individuals_everywhere)⟩

/-- `full-free-monoid-glued-constants`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_free_monoid_glued_constants.necessary_axiom_of_infinity_t : Statements.Models.full_free_monoid_glued_constants.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_infinitely_many_propositions_everywhere)⟩

/-- `full-free-monoid-glued-constants`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_monoid_glued_constants.necessary_relational_choice_r : Statements.Models.full_free_monoid_glued_constants.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))⟩

/-- `full-free-monoid-glued-constants`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_monoid_glued_constants.necessary_transversal_choice_r : Statements.Models.full_free_monoid_glued_constants.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))⟩

/-- `full-free-monoid-glued-constants`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_free_monoid_glued_constants.no_pure_contingency_r : Statements.Models.full_free_monoid_glued_constants.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_oneObject)⟩

/-- `full-free-monoid-glued-constants`: Grz fails, by the argument `recurrent-proposition-grz`. -/
theorem full_free_monoid_glued_constants.grz : Statements.Models.full_free_monoid_glued_constants.grz :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.recurrent_proposition_grz.grz (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_recurrent)⟩

/-- `full-free-monoid-glued-constants`: □Relational Choice holds, by the argument `relational-choice-full-boxed`. -/
theorem full_free_monoid_glued_constants.necessary_relational_choice_r : Statements.Models.full_free_monoid_glued_constants.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.relational_choice_full_boxed.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))⟩

/-- `full-free-monoid-glued-constants`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_free_monoid_glued_constants.relational_choice_r : Statements.Models.full_free_monoid_glued_constants.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread))⟩

/-- `full-free-monoid-glued-constants`: McKinsey fails, by the argument `split-proposition-mckinsey`. -/
theorem full_free_monoid_glued_constants.mckinsey : Statements.Models.full_free_monoid_glued_constants.mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.split_proposition_mckinsey.mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_split)⟩

/-- `full-free-monoid-glued-constants`: □McKinsey fails, by the argument `split-proposition-necessary-mckinsey`. -/
theorem full_free_monoid_glued_constants.necessary_mckinsey : Statements.Models.full_free_monoid_glued_constants.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.split_proposition_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_split_somewhere)⟩

/-- `full-free-monoid-glued-constants`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_free_monoid_glued_constants.transversal_choice_r : Statements.Models.full_free_monoid_glued_constants.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)))⟩

/-- `full-free-monoid-glued-constants`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_free_monoid_glued_constants.modal_dot_two : Statements.Models.full_free_monoid_glued_constants.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_undirected)⟩

/-- `full-free-monoid-glued-constants`: □.2 fails, by the argument `undirected-necessary-dot-two`. -/
theorem full_free_monoid_glued_constants.necessary_modal_dot_two : Statements.Models.full_free_monoid_glued_constants.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_undirected_somewhere)⟩

/-- `full-free-monoid-glued-constants`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_free_monoid_glued_constants.distinctness_necessary_t : Statements.Models.full_free_monoid_glued_constants.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread), Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidThread)) (Classicism.Meta.Intensional.FreeMonoidMembers.thread_unretracted)⟩

/-- `full-free-monoid-glued-constants-singleton`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_atomicity_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))⟩

/-- `full-free-monoid-glued-constants-singleton`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_rigid_comprehension_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))⟩

/-- `full-free-monoid-glued-constants-singleton`: .3 fails, by the argument `incomparable-dot-three`. -/
theorem full_free_monoid_glued_constants_singleton.modal_dot_three : Statements.Models.full_free_monoid_glued_constants_singleton.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.incomparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_incomparable)⟩

/-- `full-free-monoid-glued-constants-singleton`: □.3 fails, by the argument `incomparable-necessary-dot-three`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_modal_dot_three : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.incomparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_incomparable_somewhere)⟩

/-- `full-free-monoid-glued-constants-singleton`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_monoid_glued_constants_singleton.axiom_of_infinity_t : Statements.Models.full_free_monoid_glued_constants_singleton.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_infinitely_many_propositions)⟩

/-- `full-free-monoid-glued-constants-singleton`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_monoid_glued_constants_singleton.infinity_t : Statements.Models.full_free_monoid_glued_constants_singleton.infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_infinitely_many_propositions)⟩

/-- `full-free-monoid-glued-constants-singleton`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_intensional_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)))⟩

/-- `full-free-monoid-glued-constants-singleton`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem full_free_monoid_glued_constants_singleton.truths_are_nd_necessary : Statements.Models.full_free_monoid_glued_constants_singleton.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_actual_world_isolated)⟩

/-- `full-free-monoid-glued-constants-singleton`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_axiom_of_infinity_t : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)))) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_infinitely_many_propositions_everywhere)⟩

/-- `full-free-monoid-glued-constants-singleton`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_relational_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)))⟩

/-- `full-free-monoid-glued-constants-singleton`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_transversal_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)))⟩

/-- `full-free-monoid-glued-constants-singleton`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_free_monoid_glued_constants_singleton.no_pure_contingency_r : Statements.Models.full_free_monoid_glued_constants_singleton.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_oneObject)⟩

/-- `full-free-monoid-glued-constants-singleton`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_free_monoid_glued_constants_singleton.infinity_e : Statements.Models.full_free_monoid_glued_constants_singleton.infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_one_individual)⟩

/-- `full-free-monoid-glued-constants-singleton`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_free_monoid_glued_constants_singleton.axiom_of_infinity_e : Statements.Models.full_free_monoid_glued_constants_singleton.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_one_individual)⟩

/-- `full-free-monoid-glued-constants-singleton`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_free_monoid_glued_constants_singleton.possible_infinity_e : Statements.Models.full_free_monoid_glued_constants_singleton.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_one_individual)⟩

/-- `full-free-monoid-glued-constants-singleton`: Grz fails, by the argument `recurrent-proposition-grz`. -/
theorem full_free_monoid_glued_constants_singleton.grz : Statements.Models.full_free_monoid_glued_constants_singleton.grz :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.recurrent_proposition_grz.grz (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_recurrent)⟩

/-- `full-free-monoid-glued-constants-singleton`: □Relational Choice holds, by the argument `relational-choice-full-boxed`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_relational_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.relational_choice_full_boxed.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))⟩

/-- `full-free-monoid-glued-constants-singleton`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_free_monoid_glued_constants_singleton.relational_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton))⟩

/-- `full-free-monoid-glued-constants-singleton`: McKinsey fails, by the argument `split-proposition-mckinsey`. -/
theorem full_free_monoid_glued_constants_singleton.mckinsey : Statements.Models.full_free_monoid_glued_constants_singleton.mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.split_proposition_mckinsey.mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_split)⟩

/-- `full-free-monoid-glued-constants-singleton`: □McKinsey fails, by the argument `split-proposition-necessary-mckinsey`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_mckinsey : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.split_proposition_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_split_somewhere)⟩

/-- `full-free-monoid-glued-constants-singleton`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_free_monoid_glued_constants_singleton.transversal_choice_r : Statements.Models.full_free_monoid_glued_constants_singleton.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)))⟩

/-- `full-free-monoid-glued-constants-singleton`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_free_monoid_glued_constants_singleton.modal_dot_two : Statements.Models.full_free_monoid_glued_constants_singleton.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_undirected)⟩

/-- `full-free-monoid-glued-constants-singleton`: □.2 fails, by the argument `undirected-necessary-dot-two`. -/
theorem full_free_monoid_glued_constants_singleton.necessary_modal_dot_two : Statements.Models.full_free_monoid_glued_constants_singleton.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_undirected_somewhere)⟩

/-- `full-free-monoid-glued-constants-singleton`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_free_monoid_glued_constants_singleton.distinctness_necessary_t : Statements.Models.full_free_monoid_glued_constants_singleton.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton), Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeMonoidSingleton)) (Classicism.Meta.Intensional.FreeMonoidMembers.singleton_unretracted)⟩

/-- `full-double-retraction-glued-constants`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_double_retraction_glued_constants.necessary_atomicity_r : Statements.Models.full_double_retraction_glued_constants.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites))⟩

/-- `full-double-retraction-glued-constants`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_double_retraction_glued_constants.necessary_rigid_comprehension_r : Statements.Models.full_double_retraction_glued_constants.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites))⟩

/-- `full-double-retraction-glued-constants`: .3 fails, by the argument `incomparable-dot-three`. -/
theorem full_double_retraction_glued_constants.modal_dot_three : Statements.Models.full_double_retraction_glued_constants.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.incomparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_incomparable)⟩

/-- `full-double-retraction-glued-constants`: □.3 fails, by the argument `incomparable-necessary-dot-three`. -/
theorem full_double_retraction_glued_constants.necessary_modal_dot_three : Statements.Models.full_double_retraction_glued_constants.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.incomparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_incomparable_somewhere)⟩

/-- `full-double-retraction-glued-constants`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_double_retraction_glued_constants.axiom_of_infinity_t : Statements.Models.full_double_retraction_glued_constants.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites))) (Classicism.Meta.Intensional.DoubleRetractionSites.infinitely_many_propositions)⟩

/-- `full-double-retraction-glued-constants`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_double_retraction_glued_constants.infinity_t : Statements.Models.full_double_retraction_glued_constants.infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites))) (Classicism.Meta.Intensional.DoubleRetractionSites.infinitely_many_propositions)⟩

/-- `full-double-retraction-glued-constants`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_double_retraction_glued_constants.necessary_intensional_choice_r : Statements.Models.full_double_retraction_glued_constants.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_double_retraction_glued_constants.truths_are_nd_necessary : Statements.Models.full_double_retraction_glued_constants.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.returning)⟩

/-- `full-double-retraction-glued-constants`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_double_retraction_glued_constants.necessary_relational_choice_r : Statements.Models.full_double_retraction_glued_constants.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_double_retraction_glued_constants.necessary_transversal_choice_r : Statements.Models.full_double_retraction_glued_constants.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_double_retraction_glued_constants.strong_atomicity_t : Statements.Models.full_double_retraction_glued_constants.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.nonepic)⟩

/-- `full-double-retraction-glued-constants`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_double_retraction_glued_constants.fregean_axiom : Statements.Models.full_double_retraction_glued_constants.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.nonidentity)⟩

/-- `full-double-retraction-glued-constants`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_double_retraction_glued_constants.infinity_e : Statements.Models.full_double_retraction_glued_constants.infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.one_individual)⟩

/-- `full-double-retraction-glued-constants`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_double_retraction_glued_constants.axiom_of_infinity_e : Statements.Models.full_double_retraction_glued_constants.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.one_individual)⟩

/-- `full-double-retraction-glued-constants`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_double_retraction_glued_constants.possible_infinity_e : Statements.Models.full_double_retraction_glued_constants.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.one_individual)⟩

/-- `full-double-retraction-glued-constants`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_double_retraction_glued_constants.potential_infinity_e : Statements.Models.full_double_retraction_glued_constants.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.one_individual)⟩

/-- `full-double-retraction-glued-constants`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_double_retraction_glued_constants.relational_choice_r : Statements.Models.full_double_retraction_glued_constants.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites))⟩

/-- `full-double-retraction-glued-constants`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_double_retraction_glued_constants.rigid_power_r : Statements.Models.full_double_retraction_glued_constants.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_double_retraction_glued_constants.necessary_rigid_power_r : Statements.Models.full_double_retraction_glued_constants.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: Strong Actuality fails, by the argument `separated-retractions-strong-actuality`. -/
theorem full_double_retraction_glued_constants.strong_actuality : Statements.Models.full_double_retraction_glued_constants.strong_actuality :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.separated_retractions_strong_actuality.strong_actuality (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.separated)⟩

/-- `full-double-retraction-glued-constants`: McKinsey fails, by the argument `split-proposition-mckinsey`. -/
theorem full_double_retraction_glued_constants.mckinsey : Statements.Models.full_double_retraction_glued_constants.mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.split_proposition_mckinsey.mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_split)⟩

/-- `full-double-retraction-glued-constants`: □McKinsey fails, by the argument `split-proposition-necessary-mckinsey`. -/
theorem full_double_retraction_glued_constants.necessary_mckinsey : Statements.Models.full_double_retraction_glued_constants.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.split_proposition_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_split_somewhere)⟩

/-- `full-double-retraction-glued-constants`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_double_retraction_glued_constants.transversal_choice_r : Statements.Models.full_double_retraction_glued_constants.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)))⟩

/-- `full-double-retraction-glued-constants`: .2 fails, by the argument `undirected-dot-two`. -/
theorem full_double_retraction_glued_constants.modal_dot_two : Statements.Models.full_double_retraction_glued_constants.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.undirected_dot_two.modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_undirected)⟩

/-- `full-double-retraction-glued-constants`: □.2 fails, by the argument `undirected-necessary-dot-two`. -/
theorem full_double_retraction_glued_constants.necessary_modal_dot_two : Statements.Models.full_double_retraction_glued_constants.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.undirected_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.FreeMonoidMembers.dr_undirected_somewhere)⟩

/-- `full-double-retraction-glued-constants`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_double_retraction_glued_constants.distinctness_necessary_t : Statements.Models.full_double_retraction_glued_constants.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites), Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.doubleRetractionSites)) (Classicism.Meta.Intensional.DoubleRetractionSites.unretracted)⟩

/-- `full-free-product-glued-constants`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem full_free_product_glued_constants.necessary_atomicity_r : Statements.Models.full_free_product_glued_constants.necessary_atomicity_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites))⟩

/-- `full-free-product-glued-constants`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem full_free_product_glued_constants.necessary_rigid_comprehension_r : Statements.Models.full_free_product_glued_constants.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites))⟩

/-- `full-free-product-glued-constants`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_product_glued_constants.axiom_of_infinity_t : Statements.Models.full_free_product_glued_constants.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites))) (Classicism.Meta.Intensional.FreeProductSites.infinitely_many_propositions)⟩

/-- `full-free-product-glued-constants`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem full_free_product_glued_constants.infinity_t : Statements.Models.full_free_product_glued_constants.infinity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites))) (Classicism.Meta.Intensional.FreeProductSites.infinitely_many_propositions)⟩

/-- `full-free-product-glued-constants`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem full_free_product_glued_constants.necessary_intensional_choice_r : Statements.Models.full_free_product_glued_constants.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: Truths are ND-necessary fails, by the argument `nd-necessity-returning-arrow`. -/
theorem full_free_product_glued_constants.truths_are_nd_necessary : Statements.Models.full_free_product_glued_constants.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.nd_necessity_returning_arrow.truths_are_nd_necessary (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.returning)⟩

/-- `full-free-product-glued-constants`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_product_glued_constants.necessary_relational_choice_r : Statements.Models.full_free_product_glued_constants.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem full_free_product_glued_constants.necessary_transversal_choice_r : Statements.Models.full_free_product_glued_constants.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.codomainIntensions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem full_free_product_glued_constants.no_pure_contingency_r : Statements.Models.full_free_product_glued_constants.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.oneObject)⟩

/-- `full-free-product-glued-constants`: Strong Atomicity (type t) fails, by the argument `nonepic-strong-atomicity`. -/
theorem full_free_product_glued_constants.strong_atomicity_t : Statements.Models.full_free_product_glued_constants.strong_atomicity_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.nonepic_strong_atomicity.strong_atomicity_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.nonepic)⟩

/-- `full-free-product-glued-constants`: Fregean Axiom fails, by the argument `nonidentity-arrow`. -/
theorem full_free_product_glued_constants.fregean_axiom : Statements.Models.full_free_product_glued_constants.fregean_axiom :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.nonidentity_arrow.fregean_axiom (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.nonidentity)⟩

/-- `full-free-product-glued-constants`: Infinity Schema (type e) fails, by the argument `one-individual`. -/
theorem full_free_product_glued_constants.infinity_e : Statements.Models.full_free_product_glued_constants.infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.one_individual.infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.one_individual)⟩

/-- `full-free-product-glued-constants`: Axiom of Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_free_product_glued_constants.axiom_of_infinity_e : Statements.Models.full_free_product_glued_constants.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.one_individual.axiom_of_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.one_individual)⟩

/-- `full-free-product-glued-constants`: Possible Infinity (type e) fails, by the argument `one-individual`. -/
theorem full_free_product_glued_constants.possible_infinity_e : Statements.Models.full_free_product_glued_constants.possible_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.one_individual.possible_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.one_individual)⟩

/-- `full-free-product-glued-constants`: Potential Infinity (type e) fails, by the argument `potential-infinity-one-individual`. -/
theorem full_free_product_glued_constants.potential_infinity_e : Statements.Models.full_free_product_glued_constants.potential_infinity_e :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.potential_infinity_one_individual.potential_infinity_e (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.one_individual)⟩

/-- `full-free-product-glued-constants`: Relational Choice holds, by the argument `relational-choice-full`. -/
theorem full_free_product_glued_constants.relational_choice_r : Statements.Models.full_free_product_glued_constants.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.relational_choice_full.relational_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites))⟩

/-- `full-free-product-glued-constants`: Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_free_product_glued_constants.rigid_power_r : Statements.Models.full_free_product_glued_constants.rigid_power_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.rigid_power_tight.rigid_power_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: □Rigid Power holds, by the argument `rigid-power-tight`. -/
theorem full_free_product_glued_constants.necessary_rigid_power_r : Statements.Models.full_free_product_glued_constants.necessary_rigid_power_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.rigid_power_tight.necessary_rigid_power_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.rigidHaecceityDisjunctions (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem full_free_product_glued_constants.transversal_choice_r : Statements.Models.full_free_product_glued_constants.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)))⟩

/-- `full-free-product-glued-constants`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem full_free_product_glued_constants.distinctness_necessary_t : Statements.Models.full_free_product_glued_constants.distinctness_necessary_t :=
  ⟨Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites), Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Intensional.GluedData.model (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.isModel (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.GluedData.full (Classicism.Meta.Intensional.freeProductSites)) (Classicism.Meta.Intensional.FreeProductSites.unretracted)⟩

/-- `finite-support-permutations`: Axiom of Infinity (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem finite_support_permutations.axiom_of_infinity_e : Statements.Models.finite_support_permutations.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_individuals.axiom_of_infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividuals (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: Infinity Schema (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem finite_support_permutations.infinity_e : Statements.Models.finite_support_permutations.infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_individuals.infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividuals (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem finite_support_permutations.axiom_of_infinity_t : Statements.Models.finite_support_permutations.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositions_of_infinite (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem finite_support_permutations.infinity_t : Statements.Models.finite_support_permutations.infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositions_of_infinite (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem finite_support_permutations.necessary_intensional_choice_r : Statements.Models.finite_support_permutations.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem finite_support_permutations.necessary_axiom_of_infinity_e : Statements.Models.finite_support_permutations.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividualsEverywhere (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem finite_support_permutations.necessary_axiom_of_infinity_t : Statements.Models.finite_support_permutations.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositionsEverywhere (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem finite_support_permutations.necessary_relational_choice_r : Statements.Models.finite_support_permutations.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem finite_support_permutations.necessary_transversal_choice_r : Statements.Models.finite_support_permutations.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_permutations.no_pure_contingency_r : Statements.Models.finite_support_permutations.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.MonoidModel.oneObject (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_permutations.mckinsey : Statements.Models.finite_support_permutations.mckinsey :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Monoids.perm_split)⟩

/-- `finite-support-permutations`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_permutations.transversal_choice_r : Statements.Models.finite_support_permutations.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-permutations`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_permutations.independence_signature_r : Statements.Models.finite_support_permutations.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Perms.model_isModel), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Perms.model_isModel)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.Perms.model_isModel))⟩

/-- `finite-support-permutations`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_permutations.no_contingency_signature_r : Statements.Models.finite_support_permutations.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Perms.model_isModel), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.Perms.model_isModel)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.Perms.model_isModel)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_permutations.no_pure_contingency_r).2))⟩

/-- `finite-support-permutations-sigma-independent-pair`: ND holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_permutations.distinctness_necessary_r`). -/
theorem finite_support_permutations_sigma_independent_pair.distinctness_necessary_r : Statements.Models.finite_support_permutations_sigma_independent_pair.distinctness_necessary_r :=
  Classicism.Map.Models.finite_support_permutations.distinctness_necessary_r

/-- `finite-support-permutations-sigma-independent-pair`: Atomlessness holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_permutations.atomlessness`). -/
theorem finite_support_permutations_sigma_independent_pair.atomlessness : Statements.Models.finite_support_permutations_sigma_independent_pair.atomlessness :=
  Classicism.Map.Models.finite_support_permutations.atomlessness

/-- `finite-support-permutations-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_permutations.boolean_completeness_r`). -/
theorem finite_support_permutations_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_permutations_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_permutations.boolean_completeness_r

/-- `finite-support-permutations-sigma-independent-pair`: Axiom of Infinity (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem finite_support_permutations_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_permutations_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_individuals.axiom_of_infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividuals (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: Infinity Schema (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem finite_support_permutations_sigma_independent_pair.infinity_e : Statements.Models.finite_support_permutations_sigma_independent_pair.infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_individuals.infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividuals (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem finite_support_permutations_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.finite_support_permutations_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositions_of_infinite (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem finite_support_permutations_sigma_independent_pair.infinity_t : Statements.Models.finite_support_permutations_sigma_independent_pair.infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositions_of_infinite (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: □Intensional Choice holds, by the argument `intensional-choice-well-ordering`. -/
theorem finite_support_permutations_sigma_independent_pair.necessary_intensional_choice_r : Statements.Models.finite_support_permutations_sigma_independent_pair.necessary_intensional_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.intensional_choice_well_ordering.necessary_intensional_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyIndividualsEverywhere (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: □Axiom of Infinity (type t) holds, by the argument `necessary-axiom-of-infinity-propositions`. -/
theorem finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_t : Statements.Models.finite_support_permutations_sigma_independent_pair.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_axiom_of_infinity_propositions.necessary_axiom_of_infinity_t (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)) (Classicism.Meta.Intensional.MonoidModel.infinitelyManyPropositionsEverywhere (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: □Relational Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem finite_support_permutations_sigma_independent_pair.necessary_relational_choice_r : Statements.Models.finite_support_permutations_sigma_independent_pair.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_relational_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations-sigma-independent-pair`: □Transversal Choice holds, by the argument `necessary-relational-choice-codomain-intensions`. -/
theorem finite_support_permutations_sigma_independent_pair.necessary_transversal_choice_r : Statements.Models.finite_support_permutations_sigma_independent_pair.necessary_transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.necessary_relational_choice_codomain_intensions.necessary_transversal_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_codomainIntensions _ _ _ _)⟩

/-- `finite-support-permutations-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_permutations_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_permutations_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.MonoidModel.oneObject (Equiv.Perm ℕ))⟩

/-- `finite-support-permutations-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_permutations_sigma_independent_pair.mckinsey : Statements.Models.finite_support_permutations_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Monoids.perm_split)⟩

/-- `finite-support-permutations-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_permutations_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_permutations_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.Perms.model_isModel, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.Perms.model) (Classicism.Meta.Intensional.Perms.model_isModel) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-monotone-surjections`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_monotone_surjections.axiom_of_infinity_e : Statements.Models.finite_support_monotone_surjections.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.monoSurj) ⟩

/-- `finite-support-monotone-surjections`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_monotone_surjections.boolean_completeness_t : Statements.Models.finite_support_monotone_surjections.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.monoSurj) (Classicism.Meta.Intensional.Monoids.monoSurj_noLeastPinnedCover)⟩

/-- `finite-support-monotone-surjections`: Weakly Inextensible Comprehension fails, by `finite-support-one-object`'s argument `weakly-inextensible-comprehension`. -/
theorem finite_support_monotone_surjections.weakly_inextensible_comprehension_r : Statements.Models.finite_support_monotone_surjections.weakly_inextensible_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.weakly_inextensible_comprehension.weakly_inextensible_comprehension_r (Classicism.Meta.Intensional.Monoids.monoSurj) (Classicism.Meta.Intensional.Monoids.monoSurj_evensAvoidable)⟩

/-- `finite-support-monotone-surjections`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_monotone_surjections.barcan_r : Statements.Models.finite_support_monotone_surjections.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ fun k => k.2.2)⟩

/-- `finite-support-monotone-surjections`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_monotone_surjections.modal_dot_three : Statements.Models.finite_support_monotone_surjections.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_crossing)⟩

/-- `finite-support-monotone-surjections`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_monotone_surjections.necessary_modal_dot_three : Statements.Models.finite_support_monotone_surjections.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.monoSurj_crossing)⟩

/-- `finite-support-monotone-surjections`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_monotone_surjections.mckinsey : Statements.Models.finite_support_monotone_surjections.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_eventuallyFixed)⟩

/-- `finite-support-monotone-surjections`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_monotone_surjections.modal_dot_two : Statements.Models.finite_support_monotone_surjections.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_eventuallyFixed)⟩

/-- `finite-support-monotone-surjections`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_monotone_surjections.no_pure_contingency_r : Statements.Models.finite_support_monotone_surjections.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.monoSurj))⟩

/-- `finite-support-monotone-surjections`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_monotone_surjections.grz : Statements.Models.finite_support_monotone_surjections.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_nonIncreasing)⟩

/-- `finite-support-monotone-surjections`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_monotone_surjections.transversal_choice_r : Statements.Models.finite_support_monotone_surjections.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-monotone-surjections`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_monotone_surjections.independence_signature_r : Statements.Models.finite_support_monotone_surjections.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)))⟩

/-- `finite-support-monotone-surjections`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_monotone_surjections.no_contingency_signature_r : Statements.Models.finite_support_monotone_surjections.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_monotone_surjections.no_pure_contingency_r).2))⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Atomlessness holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_surjections.atomlessness`). -/
theorem finite_support_monotone_surjections_sigma_independent_pair.atomlessness : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.atomlessness :=
  Classicism.Map.Models.finite_support_monotone_surjections.atomlessness

/-- `finite-support-monotone-surjections-sigma-independent-pair`: ND fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_surjections.distinctness_necessary_r`). -/
theorem finite_support_monotone_surjections_sigma_independent_pair.distinctness_necessary_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.distinctness_necessary_r :=
  Classicism.Map.Models.finite_support_monotone_surjections.distinctness_necessary_r

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_surjections.boolean_completeness_r`). -/
theorem finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_monotone_surjections.boolean_completeness_r

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.monoSurj) ⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_t : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.monoSurj) (Classicism.Meta.Intensional.Monoids.monoSurj_noLeastPinnedCover)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Weakly Inextensible Comprehension fails, by `finite-support-one-object`'s argument `weakly-inextensible-comprehension`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.weakly_inextensible_comprehension_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.weakly_inextensible_comprehension_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.finite_support_one_object.weakly_inextensible_comprehension.weakly_inextensible_comprehension_r (Classicism.Meta.Intensional.Monoids.monoSurj) (Classicism.Meta.Intensional.Monoids.monoSurj_evensAvoidable)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.barcan_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ fun k => k.2.2)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_crossing)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.monoSurj_crossing)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.mckinsey : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_eventuallyFixed)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_eventuallyFixed)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.monoSurj))⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.grz : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Monoids.monoSurj_nonIncreasing)⟩

/-- `finite-support-monotone-surjections-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_monotone_surjections_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_monotone_surjections_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-monotone-maps`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_monotone_maps.axiom_of_infinity_e : Statements.Models.finite_support_monotone_maps.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono) ⟩

/-- `finite-support-monotone-maps`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_monotone_maps.barcan_r : Statements.Models.finite_support_monotone_maps.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono) (Classicism.Map.Meets.finite_support_monotone_maps.positive_preserving)⟩

/-- `finite-support-monotone-maps`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_monotone_maps.modal_dot_three : Statements.Models.finite_support_monotone_maps.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_monotone_maps.necessary_modal_dot_three : Statements.Models.finite_support_monotone_maps.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_monotone_maps.modal_dot_two : Statements.Models.finite_support_monotone_maps.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_directed)⟩

/-- `finite-support-monotone-maps`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_monotone_maps.no_pure_contingency_r : Statements.Models.finite_support_monotone_maps.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono))⟩

/-- `finite-support-monotone-maps`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_monotone_maps.mckinsey : Statements.Models.finite_support_monotone_maps.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_split)⟩

/-- `finite-support-monotone-maps`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_monotone_maps.transversal_choice_r : Statements.Models.finite_support_monotone_maps.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-monotone-maps-sigma-top`: Atomlessness holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_maps.atomlessness`). -/
theorem finite_support_monotone_maps_sigma_top.atomlessness : Statements.Models.finite_support_monotone_maps_sigma_top.atomlessness :=
  Classicism.Map.Models.finite_support_monotone_maps.atomlessness

/-- `finite-support-monotone-maps-sigma-top`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_maps.boolean_completeness_r`). -/
theorem finite_support_monotone_maps_sigma_top.boolean_completeness_r : Statements.Models.finite_support_monotone_maps_sigma_top.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_monotone_maps.boolean_completeness_r

/-- `finite-support-monotone-maps-sigma-top`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_monotone_maps_sigma_top.axiom_of_infinity_e : Statements.Models.finite_support_monotone_maps_sigma_top.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono) ⟩

/-- `finite-support-monotone-maps-sigma-top`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_monotone_maps_sigma_top.barcan_r : Statements.Models.finite_support_monotone_maps_sigma_top.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono) (Classicism.Map.Meets.finite_support_monotone_maps.positive_preserving)⟩

/-- `finite-support-monotone-maps-sigma-top`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_monotone_maps_sigma_top.modal_dot_three : Statements.Models.finite_support_monotone_maps_sigma_top.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps-sigma-top`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_monotone_maps_sigma_top.necessary_modal_dot_three : Statements.Models.finite_support_monotone_maps_sigma_top.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps-sigma-top`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_monotone_maps_sigma_top.modal_dot_two : Statements.Models.finite_support_monotone_maps_sigma_top.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_directed)⟩

/-- `finite-support-monotone-maps-sigma-top`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_monotone_maps_sigma_top.no_pure_contingency_r : Statements.Models.finite_support_monotone_maps_sigma_top.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono))⟩

/-- `finite-support-monotone-maps-sigma-top`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_monotone_maps_sigma_top.mckinsey : Statements.Models.finite_support_monotone_maps_sigma_top.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_split)⟩

/-- `finite-support-monotone-maps-sigma-top`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_monotone_maps_sigma_top.transversal_choice_r : Statements.Models.finite_support_monotone_maps_sigma_top.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-monotone-maps-sigma-top`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_monotone_maps_sigma_top.independence_signature_r : Statements.Models.finite_support_monotone_maps_sigma_top.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)))⟩

/-- `finite-support-monotone-maps-sigma-top`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_monotone_maps_sigma_top.no_contingency_signature_r : Statements.Models.finite_support_monotone_maps_sigma_top.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_monotone_maps_sigma_top.no_pure_contingency_r).2))⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: Atomlessness holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_maps.atomlessness`). -/
theorem finite_support_monotone_maps_sigma_independent_pair.atomlessness : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.atomlessness :=
  Classicism.Map.Models.finite_support_monotone_maps.atomlessness

/-- `finite-support-monotone-maps-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_monotone_maps.boolean_completeness_r`). -/
theorem finite_support_monotone_maps_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_monotone_maps.boolean_completeness_r

/-- `finite-support-monotone-maps-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono) ⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.barcan_r : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono) (Classicism.Map.Meets.finite_support_monotone_maps.positive_preserving)⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono_crossing)⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_directed)⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono))⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.mckinsey : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Monoids.mono_split)⟩

/-- `finite-support-monotone-maps-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_monotone_maps_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_monotone_maps_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono01) ⟩

/-- `finite-support-identity-or-collapse`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse.actuality : Statements.Models.finite_support_identity_or_collapse.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Mono01.onePinned)⟩

/-- `finite-support-identity-or-collapse`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse.atomicity_r : Statements.Models.finite_support_identity_or_collapse.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse.atomicity_t : Statements.Models.finite_support_identity_or_collapse.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_identity_or_collapse.barcan_r : Statements.Models.finite_support_identity_or_collapse.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.positive_preserving)⟩

/-- `finite-support-identity-or-collapse`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse.modal_dot_three : Statements.Models.finite_support_identity_or_collapse.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_identity_or_collapse.modal_dot_two : Statements.Models.finite_support_identity_or_collapse.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_directed)⟩

/-- `finite-support-identity-or-collapse`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono01))⟩

/-- `finite-support-identity-or-collapse`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_identity_or_collapse.mckinsey : Statements.Models.finite_support_identity_or_collapse.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_split)⟩

/-- `finite-support-identity-or-collapse`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_identity_or_collapse.independence_signature_r : Statements.Models.finite_support_identity_or_collapse.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)))⟩

/-- `finite-support-identity-or-collapse`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_identity_or_collapse.no_contingency_signature_r : Statements.Models.finite_support_identity_or_collapse.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_identity_or_collapse.no_pure_contingency_r).2))⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_identity_or_collapse.boolean_completeness_r`). -/
theorem finite_support_identity_or_collapse_sigma_true_atom.boolean_completeness_r : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_identity_or_collapse.boolean_completeness_r

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono01) ⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.actuality : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Mono01.onePinned)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.atomicity_r : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.atomicity_t : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.barcan_r : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.positive_preserving)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.modal_dot_three : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.modal_dot_two : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_directed)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono01))⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.mckinsey : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_split)⟩

/-- `finite-support-identity-or-collapse-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse_sigma_true_atom.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_identity_or_collapse.boolean_completeness_r`). -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_identity_or_collapse.boolean_completeness_r

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.mono01) ⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.actuality : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Mono01.onePinned)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.atomicity_r : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.atomicity_t : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: BF fails, by `finite-support-one-object`'s argument `barcan-positive`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.barcan_r : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.finite_support_one_object.barcan_positive.barcan_r (Classicism.Meta.Intensional.Monoids.mono01) (Classicism.Map.Meets.finite_support_identity_or_collapse.positive_preserving)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.mono01_crossing)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_directed)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.mono01))⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.mckinsey : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Monoids.mono01_split)⟩

/-- `finite-support-identity-or-collapse-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.mono01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse-surjections`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse_surjections.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse_surjections.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.monoSurj01) ⟩

/-- `finite-support-identity-or-collapse-surjections`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse_surjections.actuality : Statements.Models.finite_support_identity_or_collapse_surjections.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.MonoSurj01.onePinned)⟩

/-- `finite-support-identity-or-collapse-surjections`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections.atomicity_r : Statements.Models.finite_support_identity_or_collapse_surjections.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections.atomicity_t : Statements.Models.finite_support_identity_or_collapse_surjections.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_identity_or_collapse_surjections.boolean_completeness_t : Statements.Models.finite_support_identity_or_collapse_surjections.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.Monoids.monoSurj01_noLeastPinnedCover)⟩

/-- `finite-support-identity-or-collapse-surjections`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_identity_or_collapse_surjections.barcan_r : Statements.Models.finite_support_identity_or_collapse_surjections.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ fun k => k.2.2.1)⟩

/-- `finite-support-identity-or-collapse-surjections`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections.modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections.mckinsey : Statements.Models.finite_support_identity_or_collapse_surjections.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections.modal_dot_two : Statements.Models.finite_support_identity_or_collapse_surjections.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse_surjections.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse_surjections.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.monoSurj01))⟩

/-- `finite-support-identity-or-collapse-surjections`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_identity_or_collapse_surjections.grz : Statements.Models.finite_support_identity_or_collapse_surjections.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_nonIncreasing)⟩

/-- `finite-support-identity-or-collapse-surjections`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse_surjections.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse_surjections.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse-surjections`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_identity_or_collapse_surjections.independence_signature_r : Statements.Models.finite_support_identity_or_collapse_surjections.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)))⟩

/-- `finite-support-identity-or-collapse-surjections`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_identity_or_collapse_surjections.no_contingency_signature_r : Statements.Models.finite_support_identity_or_collapse_surjections.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_identity_or_collapse_surjections.no_pure_contingency_r).2))⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_identity_or_collapse_surjections.boolean_completeness_r`). -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_identity_or_collapse_surjections.boolean_completeness_r

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.monoSurj01) ⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.actuality : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.MonoSurj01.onePinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_t : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_t : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.Monoids.monoSurj01_noLeastPinnedCover)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.barcan_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ fun k => k.2.2.1)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.mckinsey : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_two : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.monoSurj01))⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.grz : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_nonIncreasing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_true_atom.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_identity_or_collapse_surjections.boolean_completeness_r`). -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_identity_or_collapse_surjections.boolean_completeness_r

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.monoSurj01) ⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.actuality : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.MonoSurj01.onePinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Atomicity fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_r (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Atomicity (type t) fails, by `finite-support-one-object`'s argument `collapsing-atomless`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_t : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.atomicity_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.collapsing_atomless.atomicity_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Map.Meets.finite_support_identity_or_collapse_surjections.collapse_unpinned)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_t : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.monoSurj01) (Classicism.Meta.Intensional.Monoids.monoSurj01_noLeastPinnedCover)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.barcan_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ fun k => k.2.2.1)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.monoSurj01_crossing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.mckinsey : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_eventuallyFixed)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.monoSurj01))⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.grz : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Monoids.monoSurj01_nonIncreasing)⟩

/-- `finite-support-identity-or-collapse-surjections-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_identity_or_collapse_surjections_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_identity_or_collapse_surjections_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.monoSurj01)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-truncations`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_truncations.modal_dot_three : Statements.Models.finite_support_truncations.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_comparable)⟩

/-- `finite-support-truncations`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_truncations.necessary_modal_dot_three : Statements.Models.finite_support_truncations.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_comparable_everywhere)⟩

/-- `finite-support-truncations`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncations.mckinsey : Statements.Models.finite_support_truncations.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_eventuallyFixed)⟩

/-- `finite-support-truncations`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncations.modal_dot_two : Statements.Models.finite_support_truncations.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_eventuallyFixed)⟩

/-- `finite-support-truncations`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_truncations.no_pure_contingency_r : Statements.Models.finite_support_truncations.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.truncs))⟩

/-- `finite-support-truncations`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_truncations.grz : Statements.Models.finite_support_truncations.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_nonIncreasing)⟩

/-- `finite-support-truncations`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_truncations.transversal_choice_r : Statements.Models.finite_support_truncations.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-truncations`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_truncations.independence_signature_r : Statements.Models.finite_support_truncations.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)))⟩

/-- `finite-support-truncations`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_truncations.no_contingency_signature_r : Statements.Models.finite_support_truncations.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_truncations.no_pure_contingency_r).2))⟩

/-- `finite-support-truncations-sigma-independent-pair`: Actuality fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_truncations.actuality`). -/
theorem finite_support_truncations_sigma_independent_pair.actuality : Statements.Models.finite_support_truncations_sigma_independent_pair.actuality :=
  Classicism.Map.Models.finite_support_truncations.actuality

/-- `finite-support-truncations-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_truncations.boolean_completeness_r`). -/
theorem finite_support_truncations_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_truncations_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_truncations.boolean_completeness_r

/-- `finite-support-truncations-sigma-independent-pair`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_truncations_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_truncations_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_comparable)⟩

/-- `finite-support-truncations-sigma-independent-pair`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_truncations_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_truncations_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_comparable_everywhere)⟩

/-- `finite-support-truncations-sigma-independent-pair`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncations_sigma_independent_pair.mckinsey : Statements.Models.finite_support_truncations_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_eventuallyFixed)⟩

/-- `finite-support-truncations-sigma-independent-pair`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncations_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_truncations_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_eventuallyFixed)⟩

/-- `finite-support-truncations-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_truncations_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_truncations_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.truncs))⟩

/-- `finite-support-truncations-sigma-independent-pair`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_truncations_sigma_independent_pair.grz : Statements.Models.finite_support_truncations_sigma_independent_pair.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Monoids.truncs_nonIncreasing)⟩

/-- `finite-support-truncations-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_truncations_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_truncations_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.truncs)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-dyadic-roundings`: Tame Rigidity holds, by `finite-support-one-object`'s argument `tame-rigidity`. -/
theorem finite_support_dyadic_roundings.tame_rigidity_r : Statements.Models.finite_support_dyadic_roundings.tame_rigidity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.Monoids.pow2_arrowsFinitelyDetermined)⟩

/-- `finite-support-dyadic-roundings`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_dyadic_roundings.axiom_of_infinity_e : Statements.Models.finite_support_dyadic_roundings.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.pow2) ⟩

/-- `finite-support-dyadic-roundings`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_dyadic_roundings.actuality : Statements.Models.finite_support_dyadic_roundings.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Pow2.onePinned)⟩

/-- `finite-support-dyadic-roundings`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_dyadic_roundings.modal_dot_three : Statements.Models.finite_support_dyadic_roundings.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable)⟩

/-- `finite-support-dyadic-roundings`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_dyadic_roundings.necessary_modal_dot_three : Statements.Models.finite_support_dyadic_roundings.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable_everywhere)⟩

/-- `finite-support-dyadic-roundings`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings.mckinsey : Statements.Models.finite_support_dyadic_roundings.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings.modal_dot_two : Statements.Models.finite_support_dyadic_roundings.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_dyadic_roundings.no_pure_contingency_r : Statements.Models.finite_support_dyadic_roundings.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.pow2))⟩

/-- `finite-support-dyadic-roundings`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_dyadic_roundings.grz : Statements.Models.finite_support_dyadic_roundings.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_nonIncreasing)⟩

/-- `finite-support-dyadic-roundings`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_dyadic_roundings.transversal_choice_r : Statements.Models.finite_support_dyadic_roundings.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-dyadic-roundings`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_dyadic_roundings.independence_signature_r : Statements.Models.finite_support_dyadic_roundings.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)))⟩

/-- `finite-support-dyadic-roundings`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_dyadic_roundings.no_contingency_signature_r : Statements.Models.finite_support_dyadic_roundings.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_dyadic_roundings.no_pure_contingency_r).2))⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: BF fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_dyadic_roundings.barcan_r`). -/
theorem finite_support_dyadic_roundings_sigma_true_atom.barcan_r : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.barcan_r :=
  Classicism.Map.Models.finite_support_dyadic_roundings.barcan_r

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_dyadic_roundings.boolean_completeness_r`). -/
theorem finite_support_dyadic_roundings_sigma_true_atom.boolean_completeness_r : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_dyadic_roundings.boolean_completeness_r

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Tame Rigidity holds, by `finite-support-one-object`'s argument `tame-rigidity`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.tame_rigidity_r : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.tame_rigidity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.Monoids.pow2_arrowsFinitelyDetermined)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.axiom_of_infinity_e : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.pow2) ⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.actuality : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Pow2.onePinned)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.modal_dot_three : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.necessary_modal_dot_three : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable_everywhere)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.mckinsey : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.modal_dot_two : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.no_pure_contingency_r : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.pow2))⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.grz : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_nonIncreasing)⟩

/-- `finite-support-dyadic-roundings-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_dyadic_roundings_sigma_true_atom.transversal_choice_r : Statements.Models.finite_support_dyadic_roundings_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: BF fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_dyadic_roundings.barcan_r`). -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.barcan_r : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.barcan_r :=
  Classicism.Map.Models.finite_support_dyadic_roundings.barcan_r

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_dyadic_roundings.boolean_completeness_r`). -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.boolean_completeness_r : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_dyadic_roundings.boolean_completeness_r

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Tame Rigidity holds, by `finite-support-one-object`'s argument `tame-rigidity`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.tame_rigidity_r : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.tame_rigidity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.Monoids.pow2_arrowsFinitelyDetermined)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.pow2) ⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.actuality : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.pow2) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Pow2.onePinned)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_comparable_everywhere)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.mckinsey : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_eventuallyFixed)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.pow2))⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.grz : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Monoids.pow2_nonIncreasing)⟩

/-- `finite-support-dyadic-roundings-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_dyadic_roundings_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_dyadic_roundings_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pow2)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-truncated-shifts`: Tame Rigidity holds, by `finite-support-one-object`'s argument `tame-rigidity`. -/
theorem finite_support_truncated_shifts.tame_rigidity_r : Statements.Models.finite_support_truncated_shifts.tame_rigidity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.Monoids.shifts_arrowsFinitelyDetermined)⟩

/-- `finite-support-truncated-shifts`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_truncated_shifts.axiom_of_infinity_e : Statements.Models.finite_support_truncated_shifts.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.shifts) ⟩

/-- `finite-support-truncated-shifts`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_truncated_shifts.actuality : Statements.Models.finite_support_truncated_shifts.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Shifts.onePinned)⟩

/-- `finite-support-truncated-shifts`: Atomicity holds, by `finite-support-one-object`'s argument `atomicity`. -/
theorem finite_support_truncated_shifts.atomicity_r : Statements.Models.finite_support_truncated_shifts.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.atomicity.atomicity_r (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.MonoidModel.pinnedAtoms_of_singletons Classicism.Meta.Intensional.Monoids.Shifts.singletons)⟩

/-- `finite-support-truncated-shifts`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_truncated_shifts.boolean_completeness_t : Statements.Models.finite_support_truncated_shifts.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.Monoids.shifts_noLeastPinnedCover)⟩

/-- `finite-support-truncated-shifts`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_truncated_shifts.barcan_r : Statements.Models.finite_support_truncated_shifts.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ Classicism.Meta.Intensional.Monoids.Shifts.surj)⟩

/-- `finite-support-truncated-shifts`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_truncated_shifts.modal_dot_three : Statements.Models.finite_support_truncated_shifts.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_comparable)⟩

/-- `finite-support-truncated-shifts`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_truncated_shifts.necessary_modal_dot_three : Statements.Models.finite_support_truncated_shifts.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_comparable_everywhere)⟩

/-- `finite-support-truncated-shifts`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncated_shifts.mckinsey : Statements.Models.finite_support_truncated_shifts.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_eventuallyFixed)⟩

/-- `finite-support-truncated-shifts`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncated_shifts.modal_dot_two : Statements.Models.finite_support_truncated_shifts.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_eventuallyFixed)⟩

/-- `finite-support-truncated-shifts`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_truncated_shifts.no_pure_contingency_r : Statements.Models.finite_support_truncated_shifts.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.shifts))⟩

/-- `finite-support-truncated-shifts`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_truncated_shifts.grz : Statements.Models.finite_support_truncated_shifts.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_nonIncreasing)⟩

/-- `finite-support-truncated-shifts`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_truncated_shifts.transversal_choice_r : Statements.Models.finite_support_truncated_shifts.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-truncated-shifts`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_truncated_shifts.independence_signature_r : Statements.Models.finite_support_truncated_shifts.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)))⟩

/-- `finite-support-truncated-shifts`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_truncated_shifts.no_contingency_signature_r : Statements.Models.finite_support_truncated_shifts.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_truncated_shifts.no_pure_contingency_r).2))⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Boolean Completeness fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_truncated_shifts.boolean_completeness_r`). -/
theorem finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_r :=
  Classicism.Map.Models.finite_support_truncated_shifts.boolean_completeness_r

/-- `finite-support-truncated-shifts-sigma-true-atom`: Tame Rigidity holds, by `finite-support-one-object`'s argument `tame-rigidity`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.tame_rigidity_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.tame_rigidity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.tame_rigidity.tame_rigidity_r (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.Monoids.shifts_arrowsFinitelyDetermined)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Axiom of Infinity (type e) holds, by `finite-support-one-object`'s argument `axiom-of-infinity`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.axiom_of_infinity_e : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.axiom_of_infinity.axiom_of_infinity_e (Classicism.Meta.Intensional.Monoids.shifts) ⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Actuality holds, by `finite-support-one-object`'s argument `actual-world`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.actuality : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.actual_world.actuality (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.MonoidModel.actualWorldPinned_of_onePinned _ Classicism.Meta.Intensional.Monoids.Shifts.onePinned)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Atomicity holds, by `finite-support-one-object`'s argument `atomicity`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.atomicity_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.atomicity_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.atomicity.atomicity_r (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.MonoidModel.pinnedAtoms_of_singletons Classicism.Meta.Intensional.Monoids.Shifts.singletons)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Boolean Completeness (type t) fails, by `finite-support-one-object`'s argument `boolean-completeness-t`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_t : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.boolean_completeness_t :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.finite_support_one_object.boolean_completeness_t.boolean_completeness_t (Classicism.Meta.Intensional.Monoids.shifts) (Classicism.Meta.Intensional.Monoids.shifts_noLeastPinnedCover)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: BF holds, by the argument `barcan-d6`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.barcan_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.barcan_d6.barcan_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.d6Surjective_of_surjective _ Classicism.Meta.Intensional.Monoids.Shifts.surj)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.modal_dot_three : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_comparable)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.necessary_modal_dot_three : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_comparable_everywhere)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: McKinsey holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.mckinsey : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_eventuallyFixed)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: .2 holds, by the argument `eventually-fixed-mckinsey-dot-two`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.modal_dot_two : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.eventually_fixed_mckinsey_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_eventuallyFixed)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.no_pure_contingency_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.shifts))⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Grz holds, by the argument `non-increasing-grz`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.grz : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.grz :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.non_increasing_grz.grz (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Monoids.shifts_nonIncreasing)⟩

/-- `finite-support-truncated-shifts-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_truncated_shifts_sigma_true_atom.transversal_choice_r : Statements.Models.finite_support_truncated_shifts_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.shifts)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-pair-injections-or-collapses`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_pair_injections_or_collapses.modal_dot_three : Statements.Models.finite_support_pair_injections_or_collapses.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_crossing)⟩

/-- `finite-support-pair-injections-or-collapses`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_pair_injections_or_collapses.necessary_modal_dot_three : Statements.Models.finite_support_pair_injections_or_collapses.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.pairInjCol_crossing)⟩

/-- `finite-support-pair-injections-or-collapses`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_pair_injections_or_collapses.modal_dot_two : Statements.Models.finite_support_pair_injections_or_collapses.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_directed)⟩

/-- `finite-support-pair-injections-or-collapses`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_pair_injections_or_collapses.no_pure_contingency_r : Statements.Models.finite_support_pair_injections_or_collapses.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.pairInjCol))⟩

/-- `finite-support-pair-injections-or-collapses`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_pair_injections_or_collapses.mckinsey : Statements.Models.finite_support_pair_injections_or_collapses.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_split)⟩

/-- `finite-support-pair-injections-or-collapses`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_pair_injections_or_collapses.transversal_choice_r : Statements.Models.finite_support_pair_injections_or_collapses.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `finite-support-pair-injections-or-collapses`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem finite_support_pair_injections_or_collapses.independence_signature_r : Statements.Models.finite_support_pair_injections_or_collapses.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)))⟩

/-- `finite-support-pair-injections-or-collapses`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem finite_support_pair_injections_or_collapses.no_contingency_signature_r : Statements.Models.finite_support_pair_injections_or_collapses.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.finite_support_pair_injections_or_collapses.no_pure_contingency_r).2))⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Vicinity holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_pair_injections_or_collapses.vicinity`). -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.vicinity : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.vicinity :=
  Classicism.Map.Models.finite_support_pair_injections_or_collapses.vicinity

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: BF holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_pair_injections_or_collapses.barcan_r`). -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.barcan_r : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.barcan_r :=
  Classicism.Map.Models.finite_support_pair_injections_or_collapses.barcan_r

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Atomlessness holds, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_pair_injections_or_collapses.atomlessness`). -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.atomlessness : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.atomlessness :=
  Classicism.Map.Models.finite_support_pair_injections_or_collapses.atomlessness

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Rigid Power fails, by its member's certificate, on the same model (`Classicism.Map.Models.finite_support_pair_injections_or_collapses.rigid_power_r`). -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.rigid_power_r : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.rigid_power_r :=
  Classicism.Map.Models.finite_support_pair_injections_or_collapses.rigid_power_r

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_three : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_crossing)⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.Monoids.pairInjCol_crossing)⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_two : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_directed)⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.no_pure_contingency_r : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.oneObject (Classicism.Meta.Intensional.Monoids.pairInjCol))⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.mckinsey : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Monoids.pairInjCol_split)⟩

/-- `finite-support-pair-injections-or-collapses-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem finite_support_pair_injections_or_collapses_sigma_independent_pair.transversal_choice_r : Statements.Models.finite_support_pair_injections_or_collapses_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.MonoidModel.model (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.MonoidModel.model_isModel (Classicism.Meta.Intensional.Monoids.pairInjCol)) (Classicism.Meta.Intensional.Premodel.ideal_extFull _ _ _ _)⟩

/-- `coalesced-maximalist-root`: Intensional Choice fails, by `coalesced-sums`'s argument `intensional-choice-component`. -/
theorem coalesced_maximalist_root.intensional_choice_r : Statements.Models.coalesced_maximalist_root.intensional_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.intensional_choice_component.intensional_choice_r (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_maximalist_root.relational_choice_r : Statements.Models.coalesced_maximalist_root.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_free)⟩

/-- `coalesced-maximalist-root`: Actuality holds, by `coalesced-sums`'s argument `actuality-singleton-root`. -/
theorem coalesced_maximalist_root.actuality : Statements.Models.coalesced_maximalist_root.actuality :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.actuality_singleton_root.actuality (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_isolated)⟩

/-- `coalesced-maximalist-root`: BF (type t) fails, by `coalesced-sums`'s argument `barcan-t-component`. -/
theorem coalesced_maximalist_root.barcan_t : Statements.Models.coalesced_maximalist_root.barcan_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.barcan_t_component.barcan_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Atomicity (type t) fails, by `coalesced-sums`'s argument `atomicity-t-component`. -/
theorem coalesced_maximalist_root.atomicity_t : Statements.Models.coalesced_maximalist_root.atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.atomicity_t_component.atomicity_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Boolean Completeness (type t) fails, by `coalesced-sums`'s argument `boolean-completeness-t-component`. -/
theorem coalesced_maximalist_root.boolean_completeness_t : Statements.Models.coalesced_maximalist_root.boolean_completeness_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.boolean_completeness_t_component.boolean_completeness_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_maximalist_root.arithmetic_necessitism : Statements.Models.coalesced_maximalist_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed)⟩

/-- `coalesced-maximalist-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_maximalist_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_maximalist_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed)⟩

/-- `coalesced-maximalist-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_maximalist_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_maximalist_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed)⟩

/-- `coalesced-maximalist-root`: Self-Atomicity (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_maximalist_root.self_atomicity_t : Statements.Models.coalesced_maximalist_root.self_atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.self_atomicity_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Atoms are self-atoms (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_maximalist_root.atoms_are_self_atoms_t : Statements.Models.coalesced_maximalist_root.atoms_are_self_atoms_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.atoms_are_self_atoms_t (Classicism.Meta.Coalesced.maximalistRoot) (Classicism.Meta.Coalesced.maximalistData_complete Classicism.Meta.Coalesced.sigmaTop_closed) (Classicism.Meta.Coalesced.maximalistData_distinguished) (Classicism.Meta.Coalesced.maximalistData_fullest)⟩

/-- `coalesced-maximalist-root`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_maximalist_root.truths_are_nd_necessary : Statements.Models.coalesced_maximalist_root.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.maximalistRoot)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.maximalistRoot)) (Classicism.Meta.Coalesced.maximalistData_isolated)⟩

/-- `coalesced-single-individual-root`: Intensional Choice fails, by `coalesced-sums`'s argument `intensional-choice-component`. -/
theorem coalesced_single_individual_root.intensional_choice_r : Statements.Models.coalesced_single_individual_root.intensional_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.intensional_choice_component.intensional_choice_r (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_single_individual_root.relational_choice_r : Statements.Models.coalesced_single_individual_root.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_free)⟩

/-- `coalesced-single-individual-root`: Actuality holds, by `coalesced-sums`'s argument `actuality-singleton-root`. -/
theorem coalesced_single_individual_root.actuality : Statements.Models.coalesced_single_individual_root.actuality :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.actuality_singleton_root.actuality (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_isolated)⟩

/-- `coalesced-single-individual-root`: BF (type t) fails, by `coalesced-sums`'s argument `barcan-t-component`. -/
theorem coalesced_single_individual_root.barcan_t : Statements.Models.coalesced_single_individual_root.barcan_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.barcan_t_component.barcan_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Atomicity (type t) fails, by `coalesced-sums`'s argument `atomicity-t-component`. -/
theorem coalesced_single_individual_root.atomicity_t : Statements.Models.coalesced_single_individual_root.atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.atomicity_t_component.atomicity_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Boolean Completeness (type t) fails, by `coalesced-sums`'s argument `boolean-completeness-t-component`. -/
theorem coalesced_single_individual_root.boolean_completeness_t : Statements.Models.coalesced_single_individual_root.boolean_completeness_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.boolean_completeness_t_component.boolean_completeness_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_single_individual_root.arithmetic_necessitism : Statements.Models.coalesced_single_individual_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete)⟩

/-- `coalesced-single-individual-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_single_individual_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_single_individual_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete)⟩

/-- `coalesced-single-individual-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_single_individual_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_single_individual_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete)⟩

/-- `coalesced-single-individual-root`: Self-Atomicity (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_single_individual_root.self_atomicity_t : Statements.Models.coalesced_single_individual_root.self_atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.self_atomicity_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Atoms are self-atoms (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_single_individual_root.atoms_are_self_atoms_t : Statements.Models.coalesced_single_individual_root.atoms_are_self_atoms_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.atoms_are_self_atoms_t (Classicism.Meta.Coalesced.singleIndividualData) (Classicism.Meta.Coalesced.singleIndividualData_complete) (Classicism.Meta.Coalesced.singleIndividualData_distinguished) (Classicism.Meta.Coalesced.singleIndividualData_fullest)⟩

/-- `coalesced-single-individual-root`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_single_individual_root.truths_are_nd_necessary : Statements.Models.coalesced_single_individual_root.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.singleIndividualData)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.singleIndividualData)) (Classicism.Meta.Coalesced.singleIndividualData_isolated)⟩

/-- `coalesced-constant-indexed-root`: Intensional Choice fails, by `coalesced-sums`'s argument `intensional-choice-component`. -/
theorem coalesced_constant_indexed_root.intensional_choice_r : Statements.Models.coalesced_constant_indexed_root.intensional_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.intensional_choice_component.intensional_choice_r (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_constant_indexed_root.relational_choice_r : Statements.Models.coalesced_constant_indexed_root.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_free)⟩

/-- `coalesced-constant-indexed-root`: Actuality holds, by `coalesced-sums`'s argument `actuality-singleton-root`. -/
theorem coalesced_constant_indexed_root.actuality : Statements.Models.coalesced_constant_indexed_root.actuality :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.actuality_singleton_root.actuality (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_isolated)⟩

/-- `coalesced-constant-indexed-root`: BF (type t) fails, by `coalesced-sums`'s argument `barcan-t-component`. -/
theorem coalesced_constant_indexed_root.barcan_t : Statements.Models.coalesced_constant_indexed_root.barcan_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.barcan_t_component.barcan_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Atomicity (type t) fails, by `coalesced-sums`'s argument `atomicity-t-component`. -/
theorem coalesced_constant_indexed_root.atomicity_t : Statements.Models.coalesced_constant_indexed_root.atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.atomicity_t_component.atomicity_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Boolean Completeness (type t) fails, by `coalesced-sums`'s argument `boolean-completeness-t-component`. -/
theorem coalesced_constant_indexed_root.boolean_completeness_t : Statements.Models.coalesced_constant_indexed_root.boolean_completeness_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.boolean_completeness_t_component.boolean_completeness_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_constant_indexed_root.arithmetic_necessitism : Statements.Models.coalesced_constant_indexed_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete)⟩

/-- `coalesced-constant-indexed-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_constant_indexed_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_constant_indexed_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete)⟩

/-- `coalesced-constant-indexed-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_constant_indexed_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_constant_indexed_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete)⟩

/-- `coalesced-constant-indexed-root`: Self-Atomicity (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_constant_indexed_root.self_atomicity_t : Statements.Models.coalesced_constant_indexed_root.self_atomicity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.self_atomicity_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Atoms are self-atoms (type t) fails, by `coalesced-sums`'s argument `self-atomicity-component`. -/
theorem coalesced_constant_indexed_root.atoms_are_self_atoms_t : Statements.Models.coalesced_constant_indexed_root.atoms_are_self_atoms_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.coalesced_sums.self_atomicity_component.atoms_are_self_atoms_t (Classicism.Meta.Coalesced.constantIndexedData) (Classicism.Meta.Coalesced.constantIndexedData_complete) (Classicism.Meta.Coalesced.constantIndexedData_distinguished) (Classicism.Meta.Coalesced.constantIndexedData_fullest)⟩

/-- `coalesced-constant-indexed-root`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_constant_indexed_root.truths_are_nd_necessary : Statements.Models.coalesced_constant_indexed_root.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.constantIndexedData)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.constantIndexedData)) (Classicism.Meta.Coalesced.constantIndexedData_isolated)⟩

/-- `coalesced-all-finite-individual-domains`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_all_finite_individual_domains.relational_choice_r : Statements.Models.coalesced_all_finite_individual_domains.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel) (Classicism.Meta.Coalesced.SumData.ofAppendixE_free Classicism.Meta.Coalesced.AllFinite.comp_isModel)⟩

/-- `coalesced-all-finite-individual-domains`: Actuality holds, by `coalesced-sums`'s argument `actuality-singleton-root`. -/
theorem coalesced_all_finite_individual_domains.actuality : Statements.Models.coalesced_all_finite_individual_domains.actuality :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.coalesced_sums.actuality_singleton_root.actuality (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel) (Classicism.Meta.Coalesced.AllFinite.actualWorldIsolated)⟩

/-- `coalesced-all-finite-individual-domains`: B for pure sentences fails, by the argument `fewer-propositions-after`. -/
theorem coalesced_all_finite_individual_domains.pure_b_r : Statements.Models.coalesced_all_finite_individual_domains.pure_b_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.fewer_propositions_after.pure_b_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.fewerPropositionsAfter)⟩

/-- `coalesced-all-finite-individual-domains`: □Atomicity holds, by the argument `full-atomicity`. -/
theorem coalesced_all_finite_individual_domains.necessary_atomicity_r : Statements.Models.coalesced_all_finite_individual_domains.necessary_atomicity_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.full_atomicity.necessary_atomicity_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.full)⟩

/-- `coalesced-all-finite-individual-domains`: □BF holds, by the argument `full-epic-barcan`. -/
theorem coalesced_all_finite_individual_domains.necessary_barcan_r : Statements.Models.coalesced_all_finite_individual_domains.necessary_barcan_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.full_epic_barcan.necessary_barcan_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.epicArrows)⟩

/-- `coalesced-all-finite-individual-domains`: □Rigid Comprehension holds, by the argument `full-rigid-comprehension`. -/
theorem coalesced_all_finite_individual_domains.necessary_rigid_comprehension_r : Statements.Models.coalesced_all_finite_individual_domains.necessary_rigid_comprehension_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.full_rigid_comprehension.necessary_rigid_comprehension_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.full)⟩

/-- `coalesced-all-finite-individual-domains`: Axiom of Infinity (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem coalesced_all_finite_individual_domains.axiom_of_infinity_e : Statements.Models.coalesced_all_finite_individual_domains.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.infinitely_many_individuals.axiom_of_infinity_e (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.infinitelyManyIndividuals)⟩

/-- `coalesced-all-finite-individual-domains`: Infinity Schema (type e) holds, by the argument `infinitely-many-individuals`. -/
theorem coalesced_all_finite_individual_domains.infinity_e : Statements.Models.coalesced_all_finite_individual_domains.infinity_e :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.infinitely_many_individuals.infinity_e (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.infinitelyManyIndividuals)⟩

/-- `coalesced-all-finite-individual-domains`: Axiom of Infinity (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem coalesced_all_finite_individual_domains.axiom_of_infinity_t : Statements.Models.coalesced_all_finite_individual_domains.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.infinitely_many_propositions.axiom_of_infinity_t (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.infinitelyManyPropositions)⟩

/-- `coalesced-all-finite-individual-domains`: Infinity Schema (type t) holds, by the argument `infinitely-many-propositions`. -/
theorem coalesced_all_finite_individual_domains.infinity_t : Statements.Models.coalesced_all_finite_individual_domains.infinity_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.infinitely_many_propositions.infinity_t (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.infinitelyManyPropositions)⟩

/-- `coalesced-all-finite-individual-domains`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_all_finite_individual_domains.truths_are_nd_necessary : Statements.Models.coalesced_all_finite_individual_domains.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.actualWorldIsolated)⟩

/-- `coalesced-all-finite-individual-domains`: □Relational Choice holds, by the argument `relational-choice-full-boxed`. -/
theorem coalesced_all_finite_individual_domains.necessary_relational_choice_r : Statements.Models.coalesced_all_finite_individual_domains.necessary_relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.relational_choice_full_boxed.necessary_relational_choice_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.full)⟩

/-- `coalesced-all-finite-individual-domains`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem coalesced_all_finite_individual_domains.transversal_choice_r : Statements.Models.coalesced_all_finite_individual_domains.transversal_choice_r :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Intensional.Premodel.Full.extFull _ Classicism.Meta.Coalesced.AllFinite.full)⟩

/-- `coalesced-all-finite-individual-domains`: ND (type t) fails, by the argument `unretracted-arrow`. -/
theorem coalesced_all_finite_individual_domains.distinctness_necessary_t : Statements.Models.coalesced_all_finite_individual_domains.distinctness_necessary_t :=
  ⟨Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel), Classicism.Map.Arguments.unretracted_arrow.distinctness_necessary_t (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.AllFinite.full) (Classicism.Meta.Coalesced.AllFinite.unretractedArrow)⟩

/-- `coalesced-all-finite-individual-domains`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem coalesced_all_finite_individual_domains.independence_signature_r : Statements.Models.coalesced_all_finite_individual_domains.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.SumData.model (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)) (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Coalesced.SumData.isModel (Classicism.Meta.Coalesced.SumData.ofAppendixE Classicism.Meta.Coalesced.AllFinite.comp Classicism.Meta.Coalesced.AllFinite.comp_isModel)))⟩

/-- `coalesced-pinned-interpretations-root`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_pinned_interpretations_root.relational_choice_r : Statements.Models.coalesced_pinned_interpretations_root.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_free)⟩

/-- `coalesced-pinned-interpretations-root`: Actuality holds, by `coalesced-sums`'s argument `actuality-singleton-root`. -/
theorem coalesced_pinned_interpretations_root.actuality : Statements.Models.coalesced_pinned_interpretations_root.actuality :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.actuality_singleton_root.actuality (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpRoot_actualWorldIsolated)⟩

/-- `coalesced-pinned-interpretations-root`: □Vicinity fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_pinned_interpretations_root.necessary_vicinity : Statements.Models.coalesced_pinned_interpretations_root.necessary_vicinity :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_vicinity (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: □Weakly Inextensible Comprehension fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_pinned_interpretations_root.necessary_weakly_inextensible_comprehension_r : Statements.Models.coalesced_pinned_interpretations_root.necessary_weakly_inextensible_comprehension_r :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_weakly_inextensible_comprehension_r (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: □Transversal fails, by `coalesced-sums`'s argument `transversal-boxed`. -/
theorem coalesced_pinned_interpretations_root.necessary_transversal_r : Statements.Models.coalesced_pinned_interpretations_root.necessary_transversal_r :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.transversal_boxed.necessary_transversal_r (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_pinned_interpretations_root.arithmetic_necessitism : Statements.Models.coalesced_pinned_interpretations_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_pinned_interpretations_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.pinnedInterpData) (Classicism.Meta.Coalesced.pinnedInterpData_complete)⟩

/-- `coalesced-pinned-interpretations-root`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_pinned_interpretations_root.truths_are_nd_necessary : Statements.Models.coalesced_pinned_interpretations_root.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.pinnedInterpRoot_isModel, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.pinnedInterpRoot) (Classicism.Meta.Coalesced.pinnedInterpRoot_isModel) (Classicism.Meta.Coalesced.pinnedInterpRoot_actualWorldIsolated)⟩

/-- `coalesced-pinned-substitutions-root`: □Vicinity fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_pinned_substitutions_root.necessary_vicinity : Statements.Models.coalesced_pinned_substitutions_root.necessary_vicinity :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_vicinity (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-pinned-substitutions-root`: □Weakly Inextensible Comprehension fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_pinned_substitutions_root.necessary_weakly_inextensible_comprehension_r : Statements.Models.coalesced_pinned_substitutions_root.necessary_weakly_inextensible_comprehension_r :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_weakly_inextensible_comprehension_r (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-pinned-substitutions-root`: □Transversal fails, by `coalesced-sums`'s argument `transversal-boxed`. -/
theorem coalesced_pinned_substitutions_root.necessary_transversal_r : Statements.Models.coalesced_pinned_substitutions_root.necessary_transversal_r :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.transversal_boxed.necessary_transversal_r (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-pinned-substitutions-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_pinned_substitutions_root.arithmetic_necessitism : Statements.Models.coalesced_pinned_substitutions_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-pinned-substitutions-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-pinned-substitutions-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_pinned_substitutions_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.pinnedSubstRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.pinnedSubstData) (Classicism.Meta.Coalesced.pinnedSubstData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: Relational Choice holds, by `coalesced-sums`'s argument `relational-choice-free-root`. -/
theorem coalesced_substitutions_fullest_root.relational_choice_r : Statements.Models.coalesced_substitutions_fullest_root.relational_choice_r :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.relational_choice_free_root.relational_choice_r (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_free)⟩

/-- `coalesced-substitutions-fullest-root`: □Vicinity fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_substitutions_fullest_root.necessary_vicinity : Statements.Models.coalesced_substitutions_fullest_root.necessary_vicinity :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_vicinity (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: □Weakly Inextensible Comprehension fails, by `coalesced-sums`'s argument `pure-sentences-possible`. -/
theorem coalesced_substitutions_fullest_root.necessary_weakly_inextensible_comprehension_r : Statements.Models.coalesced_substitutions_fullest_root.necessary_weakly_inextensible_comprehension_r :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.pure_sentences_possible.necessary_weakly_inextensible_comprehension_r (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: □Transversal fails, by `coalesced-sums`'s argument `transversal-boxed`. -/
theorem coalesced_substitutions_fullest_root.necessary_transversal_r : Statements.Models.coalesced_substitutions_fullest_root.necessary_transversal_r :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.transversal_boxed.necessary_transversal_r (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: Arithmetic Necessitism holds, by `coalesced-sums`'s argument `arithmetic-necessitism-complete-components`. -/
theorem coalesced_substitutions_fullest_root.arithmetic_necessitism : Statements.Models.coalesced_substitutions_fullest_root.arithmetic_necessitism :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.arithmetic_necessitism_complete_components.arithmetic_necessitism (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: □Axiom of Infinity (type e) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_e : Statements.Models.coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_e (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-substitutions-fullest-root`: □Axiom of Infinity (type t) fails, by `coalesced-sums`'s argument `necessary-axiom-of-infinity-complete-components`. -/
theorem coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_t : Statements.Models.coalesced_substitutions_fullest_root.necessary_axiom_of_infinity_t :=
  ⟨Classicism.Meta.Coalesced.substitutionsFullestRoot_isModel, Classicism.Map.Arguments.coalesced_sums.necessary_axiom_of_infinity_complete_components.necessary_axiom_of_infinity_t (Classicism.Meta.Coalesced.substitutionsFullestData) (Classicism.Meta.Coalesced.substitutionsFullestData_complete)⟩

/-- `coalesced-definable-root`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem coalesced_definable_root.truths_are_nd_necessary : Statements.Models.coalesced_definable_root.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Coalesced.definableRoot_isModel, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Coalesced.definableRoot) (Classicism.Meta.Coalesced.definableRoot_isModel) (Classicism.Meta.Coalesced.definableRoot_actualWorldIsolated)⟩

/-- `coalesced-definable-root`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem coalesced_definable_root.independence_signature_r : Statements.Models.coalesced_definable_root.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Coalesced.definableRoot_isModel), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Coalesced.definableRoot) (Classicism.Meta.Coalesced.definableRoot_isModel)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Coalesced.definableRoot_isModel)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Coalesced.definableRoot_isModel))⟩

/-- `symmetry-constrained-full-collapse`: .3 holds, by the argument `comparable-dot-three`. -/
theorem symmetry_constrained_full_collapse.modal_dot_three : Statements.Models.symmetry_constrained_full_collapse.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_comparable)⟩

/-- `symmetry-constrained-full-collapse`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem symmetry_constrained_full_collapse.necessary_modal_dot_three : Statements.Models.symmetry_constrained_full_collapse.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_comparable_everywhere)⟩

/-- `symmetry-constrained-full-collapse`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetry_constrained_full_collapse.modal_dot_two : Statements.Models.symmetry_constrained_full_collapse.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_directed)⟩

/-- `symmetry-constrained-full-collapse`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetry_constrained_full_collapse.necessary_modal_dot_two : Statements.Models.symmetry_constrained_full_collapse.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_directed_everywhere)⟩

/-- `symmetry-constrained-full-collapse`: Grz holds, by the argument `maximal-preorder-up-to-symmetry-grz`. -/
theorem symmetry_constrained_full_collapse.grz : Statements.Models.symmetry_constrained_full_collapse.grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_grz.grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_maxPreorderSym)⟩

/-- `symmetry-constrained-full-collapse`: □Grz holds, by the argument `maximal-preorder-up-to-symmetry-necessary-grz`. -/
theorem symmetry_constrained_full_collapse.necessary_grz : Statements.Models.symmetry_constrained_full_collapse.necessary_grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_maxPreorderSym_everywhere)⟩

/-- `symmetry-constrained-full-collapse`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetry_constrained_full_collapse.truths_are_nd_necessary : Statements.Models.symmetry_constrained_full_collapse.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.actualWorldIsolated (M := Classicism.Meta.Intensional.SymFull.permsCollapses))⟩

/-- `symmetry-constrained-full-collapse`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetry_constrained_full_collapse.no_pure_contingency_r : Statements.Models.symmetry_constrained_full_collapse.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetry-constrained-full-collapse`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetry_constrained_full_collapse.mckinsey : Statements.Models.symmetry_constrained_full_collapse.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_symmetricDeadEnd)⟩

/-- `symmetry-constrained-full-collapse`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetry_constrained_full_collapse.necessary_mckinsey : Statements.Models.symmetry_constrained_full_collapse.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_symmetricDeadEnd_everywhere)⟩

/-- `symmetry-constrained-full-collapse`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem symmetry_constrained_full_collapse.transversal_choice_r : Statements.Models.symmetry_constrained_full_collapse.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.extFull (M := Classicism.Meta.Intensional.SymFull.permsCollapses))⟩

/-- `symmetry-constrained-full-collapse`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetry_constrained_full_collapse.independence_signature_r : Statements.Models.symmetry_constrained_full_collapse.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses))⟩

/-- `symmetry-constrained-full-collapse`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetry_constrained_full_collapse.no_contingency_signature_r : Statements.Models.symmetry_constrained_full_collapse.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetry_constrained_full_collapse.no_pure_contingency_r).2))⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: .3 holds, by the argument `comparable-dot-three`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_three : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.comparable_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_comparable)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □.3 holds, by the argument `comparable-necessary-dot-three`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.comparable_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_comparable_everywhere)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_two : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_directed)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_two : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_directed_everywhere)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Grz holds, by the argument `maximal-preorder-up-to-symmetry-grz`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.grz : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_grz.grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_maxPreorderSym)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □Grz holds, by the argument `maximal-preorder-up-to-symmetry-necessary-grz`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.necessary_grz : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_maxPreorderSym_everywhere)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.actualWorldIsolated (M := Classicism.Meta.Intensional.SymFull.permsCollapses))⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.no_pure_contingency_r : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.mckinsey : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_symmetricDeadEnd)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.necessary_mckinsey : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.permsCollapses_symmetricDeadEnd_everywhere)⟩

/-- `symmetry-constrained-full-collapse-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem symmetry_constrained_full_collapse_sigma_true_atom.transversal_choice_r : Statements.Models.symmetry_constrained_full_collapse_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.permsCollapses) (Classicism.Meta.Intensional.SymFull.extFull (M := Classicism.Meta.Intensional.SymFull.permsCollapses))⟩

/-- `symmetry-constrained-full-all-maps`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetry_constrained_full_all_maps.modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetry_constrained_full_all_maps.necessary_modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetry_constrained_full_all_maps.modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed)⟩

/-- `symmetry-constrained-full-all-maps`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetry_constrained_full_all_maps.necessary_modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed_everywhere)⟩

/-- `symmetry-constrained-full-all-maps`: Grz holds, by the argument `maximal-preorder-up-to-symmetry-grz`. -/
theorem symmetry_constrained_full_all_maps.grz : Statements.Models.symmetry_constrained_full_all_maps.grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_grz.grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym)⟩

/-- `symmetry-constrained-full-all-maps`: □Grz holds, by the argument `maximal-preorder-up-to-symmetry-necessary-grz`. -/
theorem symmetry_constrained_full_all_maps.necessary_grz : Statements.Models.symmetry_constrained_full_all_maps.necessary_grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym_everywhere)⟩

/-- `symmetry-constrained-full-all-maps`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetry_constrained_full_all_maps.truths_are_nd_necessary : Statements.Models.symmetry_constrained_full_all_maps.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.actualWorldIsolated (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetry_constrained_full_all_maps.no_pure_contingency_r : Statements.Models.symmetry_constrained_full_all_maps.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetry-constrained-full-all-maps`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetry_constrained_full_all_maps.mckinsey : Statements.Models.symmetry_constrained_full_all_maps.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd)⟩

/-- `symmetry-constrained-full-all-maps`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetry_constrained_full_all_maps.necessary_mckinsey : Statements.Models.symmetry_constrained_full_all_maps.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd_everywhere)⟩

/-- `symmetry-constrained-full-all-maps`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem symmetry_constrained_full_all_maps.transversal_choice_r : Statements.Models.symmetry_constrained_full_all_maps.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.extFull (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetry_constrained_full_all_maps.independence_signature_r : Statements.Models.symmetry_constrained_full_all_maps.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetry_constrained_full_all_maps.no_contingency_signature_r : Statements.Models.symmetry_constrained_full_all_maps.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps)) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetry_constrained_full_all_maps.no_pure_contingency_r).2))⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Grz holds, by the argument `maximal-preorder-up-to-symmetry-grz`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.grz : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_grz.grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □Grz holds, by the argument `maximal-preorder-up-to-symmetry-necessary-grz`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.necessary_grz : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.actualWorldIsolated (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.no_pure_contingency_r : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.mckinsey : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.necessary_mckinsey : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-true-atom`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem symmetry_constrained_full_all_maps_sigma_true_atom.transversal_choice_r : Statements.Models.symmetry_constrained_full_all_maps_sigma_true_atom.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.extFull (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymFull.allMaps_crossing)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_two : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_directed_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Grz holds, by the argument `maximal-preorder-up-to-symmetry-grz`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.grz : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_grz.grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □Grz holds, by the argument `maximal-preorder-up-to-symmetry-necessary-grz`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_grz : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_grz :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.maximal_preorder_up_to_symmetry_necessary_grz.necessary_grz (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_maxPreorderSym_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.actualWorldIsolated (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.mckinsey : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_mckinsey : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.allMaps_symmetricDeadEnd_everywhere)⟩

/-- `symmetry-constrained-full-all-maps-sigma-independent-pair`: Transversal Choice holds, by the argument `transversal-choice-extensionally-full`. -/
theorem symmetry_constrained_full_all_maps_sigma_independent_pair.transversal_choice_r : Statements.Models.symmetry_constrained_full_all_maps_sigma_independent_pair.transversal_choice_r :=
  ⟨Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps, Classicism.Map.Arguments.transversal_choice_extensionally_full.transversal_choice_r (Classicism.Meta.Intensional.SymFull.model Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.model_isModel Classicism.Meta.Intensional.SymFull.allMaps) (Classicism.Meta.Intensional.SymFull.extFull (M := Classicism.Meta.Intensional.SymFull.allMaps))⟩

/-- `symmetric-qualitative-contrast`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_contrast.relational_choice_r : Statements.Models.symmetric_qualitative_contrast.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_transposable)⟩

/-- `symmetric-qualitative-contrast`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_contrast.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_contrast.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-contrast`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_qualitative_contrast.independence_signature_r : Statements.Models.symmetric_qualitative_contrast.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase)))⟩

/-- `symmetric-qualitative-contrast-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_contrast_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_qualitative_contrast_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_transposable)⟩

/-- `symmetric-qualitative-contrast-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_contrast_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_contrast_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-contrast-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_contrast_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_qualitative_contrast_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_transposable)⟩

/-- `symmetric-qualitative-contrast-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_contrast_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_contrast_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.contrastBase) (Classicism.Meta.Intensional.SymIdeal.contrast_infinitelyManyIndividuals)⟩

/-- `symmetric-all-surjections`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_all_surjections.relational_choice_r : Statements.Models.symmetric_all_surjections.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_transposable)⟩

/-- `symmetric-all-surjections`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_all_surjections.axiom_of_infinity_e : Statements.Models.symmetric_all_surjections.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.allSurj)⟩

/-- `symmetric-all-surjections`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_all_surjections.barcan_r : Statements.Models.symmetric_all_surjections.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-all-surjections`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_all_surjections.boolean_completeness_r : Statements.Models.symmetric_all_surjections.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_hullConditions)⟩

/-- `symmetric-all-surjections`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_all_surjections.modal_dot_three : Statements.Models.symmetric_all_surjections.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymIdeal.allSurj_crossing)⟩

/-- `symmetric-all-surjections`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_all_surjections.necessary_modal_dot_three : Statements.Models.symmetric_all_surjections.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.allSurj_crossing)⟩

/-- `symmetric-all-surjections`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_all_surjections.no_pure_contingency_r : Statements.Models.symmetric_all_surjections.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-all-surjections`: McKinsey holds, by the argument `settling-arrows-mckinsey`. -/
theorem symmetric_all_surjections.mckinsey : Statements.Models.symmetric_all_surjections.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.settling_arrows_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymIdeal.allSurj_settling)⟩

/-- `symmetric-all-surjections`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_all_surjections.independence_signature_r : Statements.Models.symmetric_all_surjections.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)))⟩

/-- `symmetric-all-surjections`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_all_surjections.no_contingency_signature_r : Statements.Models.symmetric_all_surjections.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_all_surjections.no_pure_contingency_r).2))⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_all_surjections_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_all_surjections_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_transposable)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_all_surjections_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_all_surjections_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.allSurj)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_all_surjections_sigma_independent_pair.barcan_r : Statements.Models.symmetric_all_surjections_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_all_surjections_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_all_surjections_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj) (Classicism.Meta.Intensional.SymIdeal.allSurj_hullConditions)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_all_surjections_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_all_surjections_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymIdeal.allSurj_crossing)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_all_surjections_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_all_surjections_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.allSurj_crossing)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_all_surjections_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_all_surjections_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-all-surjections-sigma-independent-pair`: McKinsey holds, by the argument `settling-arrows-mckinsey`. -/
theorem symmetric_all_surjections_sigma_independent_pair.mckinsey : Statements.Models.symmetric_all_surjections_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj), Classicism.Map.Arguments.settling_arrows_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.allSurj)) (Classicism.Meta.Intensional.SymIdeal.allSurj_settling)⟩

/-- `symmetric-collapse-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair.relational_choice_r : Statements.Models.symmetric_collapse_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_transposable)⟩

/-- `symmetric-collapse-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair)⟩

/-- `symmetric-collapse-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_separable)⟩

/-- `symmetric-collapse-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_collapse_pair.barcan_r : Statements.Models.symmetric_collapse_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-collapse-pair`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair.actuality : Statements.Models.symmetric_collapse_pair.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair.boolean_completeness_r : Statements.Models.symmetric_collapse_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_hullConditions)⟩

/-- `symmetric-collapse-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair.modal_dot_three : Statements.Models.symmetric_collapse_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_collapse_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair))⟩

/-- `symmetric-collapse-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_collapse_pair.no_pure_contingency_r : Statements.Models.symmetric_collapse_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-collapse-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair.mckinsey : Statements.Models.symmetric_collapse_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_split)⟩

/-- `symmetric-collapse-pair`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_collapse_pair.independence_signature_r : Statements.Models.symmetric_collapse_pair.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)))⟩

/-- `symmetric-collapse-pair`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_collapse_pair.no_contingency_signature_r : Statements.Models.symmetric_collapse_pair.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_collapse_pair.no_pure_contingency_r).2))⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_collapse_pair_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_transposable)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_separable)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_collapse_pair_sigma_true_atom.barcan_r : Statements.Models.symmetric_collapse_pair_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair_sigma_true_atom.actuality : Statements.Models.symmetric_collapse_pair_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair_sigma_true_atom.boolean_completeness_r : Statements.Models.symmetric_collapse_pair_sigma_true_atom.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_hullConditions)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair_sigma_true_atom.modal_dot_three : Statements.Models.symmetric_collapse_pair_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_collapse_pair_sigma_true_atom.necessary_axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_sigma_true_atom.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair))⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_collapse_pair_sigma_true_atom.no_pure_contingency_r : Statements.Models.symmetric_collapse_pair_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-collapse-pair-sigma-true-atom`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair_sigma_true_atom.mckinsey : Statements.Models.symmetric_collapse_pair_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_split)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_transposable)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_separable)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.barcan_r : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.actuality : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair) (Classicism.Meta.Intensional.SymIdeal.collapsePair_hullConditions)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.collapsePair_crossing)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.collapsePair))⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-collapse-pair-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair_sigma_independent_pair.mckinsey : Statements.Models.symmetric_collapse_pair_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.collapsePair)) (Classicism.Meta.Intensional.SymIdeal.collapsePair_split)⟩

/-- `symmetric-two-object-unpinned`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_two_object_unpinned.relational_choice_r : Statements.Models.symmetric_two_object_unpinned.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_transposable)⟩

/-- `symmetric-two-object-unpinned`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_two_object_unpinned.axiom_of_infinity_e : Statements.Models.symmetric_two_object_unpinned.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_infinitelyManyIndividuals)⟩

/-- `symmetric-two-object-unpinned`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_two_object_unpinned.axiom_of_infinity_t : Statements.Models.symmetric_two_object_unpinned.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_separable)⟩

/-- `symmetric-two-object-unpinned`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_two_object_unpinned.boolean_completeness_r : Statements.Models.symmetric_two_object_unpinned.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_hullConditions)⟩

/-- `symmetric-two-object-unpinned`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_two_object_unpinned.modal_dot_three : Statements.Models.symmetric_two_object_unpinned.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_two_object_unpinned.necessary_modal_dot_three : Statements.Models.symmetric_two_object_unpinned.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_two_object_unpinned.modal_dot_two : Statements.Models.symmetric_two_object_unpinned.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed)⟩

/-- `symmetric-two-object-unpinned`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_two_object_unpinned.necessary_modal_dot_two : Statements.Models.symmetric_two_object_unpinned.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed_everywhere)⟩

/-- `symmetric-two-object-unpinned`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_two_object_unpinned.truths_are_nd_necessary : Statements.Models.symmetric_two_object_unpinned.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_actualWorldIsolated)⟩

/-- `symmetric-two-object-unpinned`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_two_object_unpinned.mckinsey : Statements.Models.symmetric_two_object_unpinned.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd)⟩

/-- `symmetric-two-object-unpinned`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetric_two_object_unpinned.necessary_mckinsey : Statements.Models.symmetric_two_object_unpinned.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd_everywhere)⟩

/-- `symmetric-two-object-unpinned`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_two_object_unpinned.independence_signature_r : Statements.Models.symmetric_two_object_unpinned.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)))⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □Boolean Completeness holds, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_two_object_unpinned.necessary_boolean_completeness_r`). -/
theorem symmetric_two_object_unpinned_sigma_true_atom.necessary_boolean_completeness_r : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_boolean_completeness_r :=
  Classicism.Map.Models.symmetric_two_object_unpinned.necessary_boolean_completeness_r

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_transposable)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_infinitelyManyIndividuals)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_t : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_separable)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.boolean_completeness_r : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_hullConditions)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.modal_dot_three : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.modal_dot_two : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_two : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed_everywhere)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_actualWorldIsolated)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.mckinsey : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd)⟩

/-- `symmetric-two-object-unpinned-sigma-true-atom`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetric_two_object_unpinned_sigma_true_atom.necessary_mckinsey : Statements.Models.symmetric_two_object_unpinned_sigma_true_atom.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd_everywhere)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □Boolean Completeness holds, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_two_object_unpinned.necessary_boolean_completeness_r`). -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.necessary_boolean_completeness_r : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_boolean_completeness_r :=
  Classicism.Map.Models.symmetric_two_object_unpinned.necessary_boolean_completeness_r

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_transposable)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_infinitelyManyIndividuals)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_separable)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.twoBase) (Classicism.Meta.Intensional.SymIdeal.two_hullConditions)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.two_crossing)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_two : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_two : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_directed_everywhere)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_actualWorldIsolated)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.mckinsey : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd)⟩

/-- `symmetric-two-object-unpinned-sigma-independent-pair`: □McKinsey holds, by the argument `symmetric-dead-end-necessary-mckinsey`. -/
theorem symmetric_two_object_unpinned_sigma_independent_pair.necessary_mckinsey : Statements.Models.symmetric_two_object_unpinned_sigma_independent_pair.necessary_mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase), Classicism.Map.Arguments.symmetric_dead_end_necessary_mckinsey.necessary_mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.twoBase)) (Classicism.Meta.Intensional.SymIdeal.two_symmetricDeadEnd_everywhere)⟩

/-- `symmetric-range-gap`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_range_gap.relational_choice_r : Statements.Models.symmetric_range_gap.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_transposable)⟩

/-- `symmetric-range-gap`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_range_gap.axiom_of_infinity_e : Statements.Models.symmetric_range_gap.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap)⟩

/-- `symmetric-range-gap`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_range_gap.axiom_of_infinity_t : Statements.Models.symmetric_range_gap.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_separable)⟩

/-- `symmetric-range-gap`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_range_gap.actuality : Statements.Models.symmetric_range_gap.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetryGroupPinned)⟩

/-- `symmetric-range-gap`: BF fails, by `symmetric-ideally-full`'s argument `barcan-fixes-or-omits`. -/
theorem symmetric_range_gap.barcan_r : Statements.Models.symmetric_range_gap.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_fixesOrOmits)⟩

/-- `symmetric-range-gap`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_range_gap.boolean_completeness_r : Statements.Models.symmetric_range_gap.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_hullConditions)⟩

/-- `symmetric-range-gap`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_range_gap.modal_dot_three : Statements.Models.symmetric_range_gap.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_range_gap.necessary_modal_dot_three : Statements.Models.symmetric_range_gap.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_range_gap.modal_dot_two : Statements.Models.symmetric_range_gap.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_directed)⟩

/-- `symmetric-range-gap`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_range_gap.truths_are_nd_necessary : Statements.Models.symmetric_range_gap.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_actualWorldIsolated)⟩

/-- `symmetric-range-gap`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_range_gap.necessary_axiom_of_infinity_e : Statements.Models.symmetric_range_gap.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap))⟩

/-- `symmetric-range-gap`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_range_gap.no_pure_contingency_r : Statements.Models.symmetric_range_gap.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-range-gap`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_range_gap.mckinsey : Statements.Models.symmetric_range_gap.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetricDeadEnd)⟩

/-- `symmetric-range-gap`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_range_gap.independence_signature_r : Statements.Models.symmetric_range_gap.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)))⟩

/-- `symmetric-range-gap`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_range_gap.no_contingency_signature_r : Statements.Models.symmetric_range_gap.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_range_gap.no_pure_contingency_r).2))⟩

/-- `symmetric-range-gap-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_range_gap_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_range_gap_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_transposable)⟩

/-- `symmetric-range-gap-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_range_gap_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_range_gap_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap)⟩

/-- `symmetric-range-gap-sigma-true-atom`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_range_gap_sigma_true_atom.axiom_of_infinity_t : Statements.Models.symmetric_range_gap_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_separable)⟩

/-- `symmetric-range-gap-sigma-true-atom`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_range_gap_sigma_true_atom.actuality : Statements.Models.symmetric_range_gap_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetryGroupPinned)⟩

/-- `symmetric-range-gap-sigma-true-atom`: BF fails, by `symmetric-ideally-full`'s argument `barcan-fixes-or-omits`. -/
theorem symmetric_range_gap_sigma_true_atom.barcan_r : Statements.Models.symmetric_range_gap_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_fixesOrOmits)⟩

/-- `symmetric-range-gap-sigma-true-atom`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_range_gap_sigma_true_atom.boolean_completeness_r : Statements.Models.symmetric_range_gap_sigma_true_atom.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_hullConditions)⟩

/-- `symmetric-range-gap-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_range_gap_sigma_true_atom.modal_dot_three : Statements.Models.symmetric_range_gap_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_range_gap_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetric_range_gap_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_range_gap_sigma_true_atom.modal_dot_two : Statements.Models.symmetric_range_gap_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_directed)⟩

/-- `symmetric-range-gap-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_range_gap_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetric_range_gap_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_actualWorldIsolated)⟩

/-- `symmetric-range-gap-sigma-true-atom`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_range_gap_sigma_true_atom.necessary_axiom_of_infinity_e : Statements.Models.symmetric_range_gap_sigma_true_atom.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap))⟩

/-- `symmetric-range-gap-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_range_gap_sigma_true_atom.no_pure_contingency_r : Statements.Models.symmetric_range_gap_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-range-gap-sigma-true-atom`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_range_gap_sigma_true_atom.mckinsey : Statements.Models.symmetric_range_gap_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetricDeadEnd)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_range_gap_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_range_gap_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_transposable)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_range_gap_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_separable)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_range_gap_sigma_independent_pair.actuality : Statements.Models.symmetric_range_gap_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetryGroupPinned)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: BF fails, by `symmetric-ideally-full`'s argument `barcan-fixes-or-omits`. -/
theorem symmetric_range_gap_sigma_independent_pair.barcan_r : Statements.Models.symmetric_range_gap_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_fixesOrOmits)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_range_gap_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_range_gap_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap) (Classicism.Meta.Intensional.SymIdeal.rangeGap_hullConditions)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_range_gap_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_range_gap_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_range_gap_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_range_gap_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.rangeGap_crossing)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_range_gap_sigma_independent_pair.modal_dot_two : Statements.Models.symmetric_range_gap_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_directed)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_range_gap_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetric_range_gap_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_actualWorldIsolated)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_range_gap_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_range_gap_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGap))⟩

/-- `symmetric-range-gap-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_range_gap_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_range_gap_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-range-gap-sigma-independent-pair`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_range_gap_sigma_independent_pair.mckinsey : Statements.Models.symmetric_range_gap_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGap)) (Classicism.Meta.Intensional.SymIdeal.rangeGap_symmetricDeadEnd)⟩

/-- `symmetric-range-gap-without-actuality`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_range_gap_without_actuality.relational_choice_r : Statements.Models.symmetric_range_gap_without_actuality.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_transposable)⟩

/-- `symmetric-range-gap-without-actuality`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_range_gap_without_actuality.axiom_of_infinity_e : Statements.Models.symmetric_range_gap_without_actuality.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)⟩

/-- `symmetric-range-gap-without-actuality`: BF fails, by `symmetric-ideally-full`'s argument `barcan-fixes-or-omits`. -/
theorem symmetric_range_gap_without_actuality.barcan_r : Statements.Models.symmetric_range_gap_without_actuality.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_fixesOrOmits)⟩

/-- `symmetric-range-gap-without-actuality`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_range_gap_without_actuality.boolean_completeness_r : Statements.Models.symmetric_range_gap_without_actuality.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_hullConditions)⟩

/-- `symmetric-range-gap-without-actuality`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_range_gap_without_actuality.modal_dot_three : Statements.Models.symmetric_range_gap_without_actuality.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_crossing)⟩

/-- `symmetric-range-gap-without-actuality`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_range_gap_without_actuality.necessary_modal_dot_three : Statements.Models.symmetric_range_gap_without_actuality.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_crossing)⟩

/-- `symmetric-range-gap-without-actuality`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_range_gap_without_actuality.modal_dot_two : Statements.Models.symmetric_range_gap_without_actuality.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_directed)⟩

/-- `symmetric-range-gap-without-actuality`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_range_gap_without_actuality.no_pure_contingency_r : Statements.Models.symmetric_range_gap_without_actuality.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-range-gap-without-actuality`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_range_gap_without_actuality.mckinsey : Statements.Models.symmetric_range_gap_without_actuality.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_symmetricDeadEnd)⟩

/-- `symmetric-range-gap-without-actuality`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_range_gap_without_actuality.independence_signature_r : Statements.Models.symmetric_range_gap_without_actuality.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)))⟩

/-- `symmetric-range-gap-without-actuality`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_range_gap_without_actuality.no_contingency_signature_r : Statements.Models.symmetric_range_gap_without_actuality.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_range_gap_without_actuality.no_pure_contingency_r).2))⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_transposable)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: BF fails, by `symmetric-ideally-full`'s argument `barcan-fixes-or-omits`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.barcan_r : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.barcan_fixes_or_omits.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_fixesOrOmits)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_hullConditions)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_crossing)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_crossing)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_two : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_directed)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-range-gap-without-actuality-sigma-independent-pair`: McKinsey holds, by the argument `symmetric-dead-end-mckinsey`. -/
theorem symmetric_range_gap_without_actuality_sigma_independent_pair.mckinsey : Statements.Models.symmetric_range_gap_without_actuality_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct), Classicism.Map.Arguments.symmetric_dead_end_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct)) (Classicism.Meta.Intensional.SymIdeal.rangeGapNoAct_symmetricDeadEnd)⟩

/-- `symmetric-qualitative-links`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_links.relational_choice_r : Statements.Models.symmetric_qualitative_links.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.transposable)⟩

/-- `symmetric-qualitative-links`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_links.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-links`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_qualitative_links.axiom_of_infinity_t : Statements.Models.symmetric_qualitative_links.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.separable)⟩

/-- `symmetric-qualitative-links`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_qualitative_links.barcan_r : Statements.Models.symmetric_qualitative_links.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-qualitative-links`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_qualitative_links.actuality : Statements.Models.symmetric_qualitative_links.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.symmetryGroupPinned)⟩

/-- `symmetric-qualitative-links`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_qualitative_links.truths_are_nd_necessary : Statements.Models.symmetric_qualitative_links.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.actualWorldIsolated)⟩

/-- `symmetric-qualitative-links`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_qualitative_links.necessary_axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.QualitativeLinks.oneObject) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals))⟩

/-- `symmetric-qualitative-links`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_qualitative_links.no_pure_contingency_r : Statements.Models.symmetric_qualitative_links.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.oneObject)⟩

/-- `symmetric-qualitative-links`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_qualitative_links.independence_signature_r : Statements.Models.symmetric_qualitative_links.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)))⟩

/-- `symmetric-qualitative-links`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_qualitative_links.no_contingency_signature_r : Statements.Models.symmetric_qualitative_links.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_qualitative_links.no_pure_contingency_r).2))⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_links_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_qualitative_links_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.transposable)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_t : Statements.Models.symmetric_qualitative_links_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.separable)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_qualitative_links_sigma_true_atom.barcan_r : Statements.Models.symmetric_qualitative_links_sigma_true_atom.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_qualitative_links_sigma_true_atom.actuality : Statements.Models.symmetric_qualitative_links_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.symmetryGroupPinned)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_qualitative_links_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetric_qualitative_links_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.actualWorldIsolated)⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_qualitative_links_sigma_true_atom.necessary_axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links_sigma_true_atom.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.QualitativeLinks.oneObject) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals))⟩

/-- `symmetric-qualitative-links-sigma-true-atom`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_qualitative_links_sigma_true_atom.no_pure_contingency_r : Statements.Models.symmetric_qualitative_links_sigma_true_atom.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.oneObject)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.transposable)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.separable)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.barcan_r : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.actuality : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.QualitativeLinks.base) (Classicism.Meta.Intensional.QualitativeLinks.symmetryGroupPinned)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.actualWorldIsolated)⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.QualitativeLinks.oneObject) (Classicism.Meta.Intensional.QualitativeLinks.infinitelyManyIndividuals))⟩

/-- `symmetric-qualitative-links-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_qualitative_links_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_qualitative_links_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.QualitativeLinks.base)) (Classicism.Meta.Intensional.QualitativeLinks.oneObject)⟩

/-- `symmetric-qualitative-contrast-at-w1`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_contrast_at_w1.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_contrast_at_w1.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁) (Classicism.Meta.Intensional.SymIdeal.contrastW₁_infinitelyManyIndividuals)⟩

/-- `symmetric-qualitative-contrast-at-w1`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_qualitative_contrast_at_w1.independence_signature_r : Statements.Models.symmetric_qualitative_contrast_at_w1.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁)))⟩

/-- `symmetric-qualitative-contrast-at-w1-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_qualitative_contrast_at_w1_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_qualitative_contrast_at_w1_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.contrastBaseW₁) (Classicism.Meta.Intensional.SymIdeal.contrastW₁_infinitelyManyIndividuals)⟩

/-- `symmetric-collapse-pair-and-point`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair_and_point.relational_choice_r : Statements.Models.symmetric_collapse_pair_and_point.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_transposable)⟩

/-- `symmetric-collapse-pair-and-point`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair_and_point.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_and_point.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_infinitelyManyIndividuals)⟩

/-- `symmetric-collapse-pair-and-point`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair_and_point.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair_and_point.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_separable)⟩

/-- `symmetric-collapse-pair-and-point`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair_and_point.actuality : Statements.Models.symmetric_collapse_pair_and_point.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair-and-point`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair_and_point.boolean_completeness_r : Statements.Models.symmetric_collapse_pair_and_point.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_hullConditions)⟩

/-- `symmetric-collapse-pair-and-point`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair_and_point.modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair_and_point.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_collapse_pair_and_point.modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed)⟩

/-- `symmetric-collapse-pair-and-point`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_collapse_pair_and_point.necessary_modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed_everywhere)⟩

/-- `symmetric-collapse-pair-and-point`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair_and_point.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair_and_point.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair-and-point`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair_and_point.mckinsey : Statements.Models.symmetric_collapse_pair_and_point.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_split)⟩

/-- `symmetric-collapse-pair-and-point`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_collapse_pair_and_point.independence_signature_r : Statements.Models.symmetric_collapse_pair_and_point.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)))⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_transposable)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_infinitelyManyIndividuals)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_separable)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.actuality : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.boolean_completeness_r : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_hullConditions)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed_everywhere)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair-and-point-sigma-true-atom`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair_and_point_sigma_true_atom.mckinsey : Statements.Models.symmetric_collapse_pair_and_point_sigma_true_atom.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_split)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_transposable)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_infinitelyManyIndividuals)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_separable)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Actuality holds, by `symmetric-ideally-full`'s argument `actuality`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.actuality : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.actuality :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.actuality.actuality (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_symmetryGroupPinned)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.ptBase) (Classicism.Meta.Intensional.SymIdeal.pt_hullConditions)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.pt_crossing)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_two : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_directed_everywhere)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: Truths are ND-necessary holds, by the argument `nd-necessity-isolated-actual-world`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.truths_are_nd_necessary : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.truths_are_nd_necessary :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.nd_necessity_isolated_actual_world.truths_are_nd_necessary (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_actualWorldIsolated)⟩

/-- `symmetric-collapse-pair-and-point-sigma-independent-pair`: McKinsey fails, by the argument `split-by-a-point-mckinsey`. -/
theorem symmetric_collapse_pair_and_point_sigma_independent_pair.mckinsey : Statements.Models.symmetric_collapse_pair_and_point_sigma_independent_pair.mckinsey :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase), Classicism.Map.Arguments.split_by_a_point_mckinsey.mckinsey (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.ptBase)) (Classicism.Meta.Intensional.SymIdeal.pt_split)⟩

/-- `symmetric-two-object-all-maps`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_two_object_all_maps.relational_choice_r : Statements.Models.symmetric_two_object_all_maps.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_transposable)⟩

/-- `symmetric-two-object-all-maps`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_two_object_all_maps.axiom_of_infinity_e : Statements.Models.symmetric_two_object_all_maps.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_infinitelyManyIndividuals)⟩

/-- `symmetric-two-object-all-maps`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_two_object_all_maps.axiom_of_infinity_t : Statements.Models.symmetric_two_object_all_maps.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_separable)⟩

/-- `symmetric-two-object-all-maps`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_two_object_all_maps.boolean_completeness_r : Statements.Models.symmetric_two_object_all_maps.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_hullConditions)⟩

/-- `symmetric-two-object-all-maps`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_two_object_all_maps.modal_dot_three : Statements.Models.symmetric_two_object_all_maps.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_crossing)⟩

/-- `symmetric-two-object-all-maps`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_two_object_all_maps.necessary_modal_dot_three : Statements.Models.symmetric_two_object_all_maps.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.allMaps_crossing)⟩

/-- `symmetric-two-object-all-maps`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_two_object_all_maps.modal_dot_two : Statements.Models.symmetric_two_object_all_maps.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_directed)⟩

/-- `symmetric-two-object-all-maps`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_two_object_all_maps.necessary_modal_dot_two : Statements.Models.symmetric_two_object_all_maps.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_directed_everywhere)⟩

/-- `symmetric-two-object-all-maps`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_two_object_all_maps.independence_signature_r : Statements.Models.symmetric_two_object_all_maps.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)))⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_transposable)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_infinitelyManyIndividuals)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_separable)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.allMapsBase) (Classicism.Meta.Intensional.SymIdeal.allMaps_hullConditions)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_crossing)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.allMaps_crossing)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: .2 holds, by the argument `directed-dot-two`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_two : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.directed_dot_two.modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_directed)⟩

/-- `symmetric-two-object-all-maps-sigma-independent-pair`: □.2 holds, by the argument `directed-necessary-dot-two`. -/
theorem symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_two : Statements.Models.symmetric_two_object_all_maps_sigma_independent_pair.necessary_modal_dot_two :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase), Classicism.Map.Arguments.directed_necessary_dot_two.necessary_modal_dot_two (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.allMapsBase)) (Classicism.Meta.Intensional.SymIdeal.allMaps_directed_everywhere)⟩

/-- `symmetric-infinite-classes`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_infinite_classes.relational_choice_r : Statements.Models.symmetric_infinite_classes.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_transposable)⟩

/-- `symmetric-infinite-classes`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_infinite_classes.axiom_of_infinity_e : Statements.Models.symmetric_infinite_classes.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.infClasses)⟩

/-- `symmetric-infinite-classes`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_infinite_classes.barcan_r : Statements.Models.symmetric_infinite_classes.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-infinite-classes`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_infinite_classes.boolean_completeness_r : Statements.Models.symmetric_infinite_classes.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_hullConditions)⟩

/-- `symmetric-infinite-classes`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_infinite_classes.modal_dot_three : Statements.Models.symmetric_infinite_classes.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymIdeal.infClasses_crossing)⟩

/-- `symmetric-infinite-classes`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_infinite_classes.necessary_modal_dot_three : Statements.Models.symmetric_infinite_classes.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.infClasses_crossing)⟩

/-- `symmetric-infinite-classes`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_infinite_classes.no_pure_contingency_r : Statements.Models.symmetric_infinite_classes.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-infinite-classes`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_infinite_classes.independence_signature_r : Statements.Models.symmetric_infinite_classes.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)))⟩

/-- `symmetric-infinite-classes`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_infinite_classes.no_contingency_signature_r : Statements.Models.symmetric_infinite_classes.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_infinite_classes.no_pure_contingency_r).2))⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_transposable)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.infClasses)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.barcan_r : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses) (Classicism.Meta.Intensional.SymIdeal.infClasses_hullConditions)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: .3 fails, by the argument `crossing-persistent-dot-three`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.modal_dot_three : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.crossing_persistent_dot_three.modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymIdeal.infClasses_crossing)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: □.3 fails, by the argument `crossing-persistent-necessary-dot-three`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.necessary_modal_dot_three : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.necessary_modal_dot_three :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.crossing_persistent_necessary_dot_three.necessary_modal_dot_three (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.Premodel.CrossingPersistentPropositions.somewhere Classicism.Meta.Intensional.SymIdeal.infClasses_crossing)⟩

/-- `symmetric-infinite-classes-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_infinite_classes_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_infinite_classes_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.infClasses)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-permutations-infinite-classes`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_permutations_infinite_classes.relational_choice_r : Statements.Models.symmetric_permutations_infinite_classes.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.permInfClasses_transposable)⟩

/-- `symmetric-permutations-infinite-classes`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_permutations_infinite_classes.axiom_of_infinity_e : Statements.Models.symmetric_permutations_infinite_classes.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.permInfClasses)⟩

/-- `symmetric-permutations-infinite-classes`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_permutations_infinite_classes.barcan_r : Statements.Models.symmetric_permutations_infinite_classes.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.permInfClasses_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-permutations-infinite-classes`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_permutations_infinite_classes.necessary_axiom_of_infinity_e : Statements.Models.symmetric_permutations_infinite_classes.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.permInfClasses))⟩

/-- `symmetric-permutations-infinite-classes`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_permutations_infinite_classes.no_pure_contingency_r : Statements.Models.symmetric_permutations_infinite_classes.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-permutations-infinite-classes`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_permutations_infinite_classes.independence_signature_r : Statements.Models.symmetric_permutations_infinite_classes.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)))⟩

/-- `symmetric-permutations-infinite-classes`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_permutations_infinite_classes.no_contingency_signature_r : Statements.Models.symmetric_permutations_infinite_classes.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_permutations_infinite_classes.no_pure_contingency_r).2))⟩

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_permutations_infinite_classes_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_permutations_infinite_classes_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.permInfClasses_transposable)⟩

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_permutations_infinite_classes_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_permutations_infinite_classes_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.permInfClasses)⟩

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_permutations_infinite_classes_sigma_independent_pair.barcan_r : Statements.Models.symmetric_permutations_infinite_classes_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses) (Classicism.Meta.Intensional.SymIdeal.permInfClasses_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_permutations_infinite_classes_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_permutations_infinite_classes_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.permInfClasses))⟩

/-- `symmetric-permutations-infinite-classes-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_permutations_infinite_classes_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_permutations_infinite_classes_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.permInfClasses)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-class-reflecting-surjections`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_class_reflecting_surjections.relational_choice_r : Statements.Models.symmetric_class_reflecting_surjections.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.classReflect_transposable)⟩

/-- `symmetric-class-reflecting-surjections`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_class_reflecting_surjections.axiom_of_infinity_e : Statements.Models.symmetric_class_reflecting_surjections.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.classReflect)⟩

/-- `symmetric-class-reflecting-surjections`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_class_reflecting_surjections.barcan_r : Statements.Models.symmetric_class_reflecting_surjections.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.classReflect_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-class-reflecting-surjections`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_class_reflecting_surjections.necessary_axiom_of_infinity_e : Statements.Models.symmetric_class_reflecting_surjections.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.classReflect))⟩

/-- `symmetric-class-reflecting-surjections`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_class_reflecting_surjections.no_pure_contingency_r : Statements.Models.symmetric_class_reflecting_surjections.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-class-reflecting-surjections`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_class_reflecting_surjections.independence_signature_r : Statements.Models.symmetric_class_reflecting_surjections.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)))⟩

/-- `symmetric-class-reflecting-surjections`: No Contingency (signature Σ) holds, by the argument `sigma-top-npc`. -/
theorem symmetric_class_reflecting_surjections.no_contingency_signature_r : Statements.Models.symmetric_class_reflecting_surjections.no_contingency_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)), Classicism.Map.Arguments.sigma_top_npc.no_contingency_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect))) (Classicism.Meta.Intensional.Premodel.holdsAx_interp_ofPure.2 ((Classicism.Map.Models.symmetric_class_reflecting_surjections.no_pure_contingency_r).2))⟩

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_class_reflecting_surjections_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_class_reflecting_surjections_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.classReflect_transposable)⟩

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_class_reflecting_surjections_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_class_reflecting_surjections_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.classReflect)⟩

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_class_reflecting_surjections_sigma_independent_pair.barcan_r : Statements.Models.symmetric_class_reflecting_surjections_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect) (Classicism.Meta.Intensional.SymIdeal.classReflect_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: □Axiom of Infinity (type e) holds, by the argument `necessary-axiom-of-infinity-individuals`. -/
theorem symmetric_class_reflecting_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e : Statements.Models.symmetric_class_reflecting_surjections_sigma_independent_pair.necessary_axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.necessary_axiom_of_infinity_individuals.necessary_axiom_of_infinity_e (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.finiteExtensionPropertiesEverywhere (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.Premodel.InfinitelyManyIndividuals.everywhere (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _) (Classicism.Meta.Intensional.SymIdeal.infinitelyManyIndividuals Classicism.Meta.Intensional.SymIdeal.classReflect))⟩

/-- `symmetric-class-reflecting-surjections-sigma-independent-pair`: No Pure Contingency holds, by the argument `no-pure-contingency-one-object`. -/
theorem symmetric_class_reflecting_surjections_sigma_independent_pair.no_pure_contingency_r : Statements.Models.symmetric_class_reflecting_surjections_sigma_independent_pair.no_pure_contingency_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect), Classicism.Map.Arguments.no_pure_contingency_one_object.no_pure_contingency_r (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.Base.toSym Classicism.Meta.Intensional.SymIdeal.classReflect)) (Classicism.Meta.Intensional.Premodel.oneObject_of_subsingleton _)⟩

/-- `symmetric-entrance-qualitative-links`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_entrance_qualitative_links.independence_signature_r : Statements.Models.symmetric_entrance_qualitative_links.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.model) (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel)) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel)) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.FixedPointEntrance.Qualitative.isModel))⟩

/-- `symmetric-entrance-qualitative-links-sigma-true-atom`: Relational Choice holds, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_entrance_qualitative_links.relational_choice_r`). -/
theorem symmetric_entrance_qualitative_links_sigma_true_atom.relational_choice_r : Statements.Models.symmetric_entrance_qualitative_links_sigma_true_atom.relational_choice_r :=
  Classicism.Map.Models.symmetric_entrance_qualitative_links.relational_choice_r

/-- `symmetric-entrance-qualitative-links-sigma-true-atom`: BF (type t) fails, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_entrance_qualitative_links.barcan_t`). -/
theorem symmetric_entrance_qualitative_links_sigma_true_atom.barcan_t : Statements.Models.symmetric_entrance_qualitative_links_sigma_true_atom.barcan_t :=
  Classicism.Map.Models.symmetric_entrance_qualitative_links.barcan_t

/-- `symmetric-finite-compression-entrance`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_finite_compression_entrance.relational_choice_r : Statements.Models.symmetric_finite_compression_entrance.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.transposable)⟩

/-- `symmetric-finite-compression-entrance`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_finite_compression_entrance.axiom_of_infinity_e : Statements.Models.symmetric_finite_compression_entrance.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.infinitelyManyIndividuals)⟩

/-- `symmetric-finite-compression-entrance`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_finite_compression_entrance.axiom_of_infinity_t : Statements.Models.symmetric_finite_compression_entrance.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.separable)⟩

/-- `symmetric-finite-compression-entrance`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_finite_compression_entrance.boolean_completeness_r : Statements.Models.symmetric_finite_compression_entrance.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.hullConditions)⟩

/-- `symmetric-finite-compression-entrance`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_finite_compression_entrance.independence_signature_r : Statements.Models.symmetric_finite_compression_entrance.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A)))⟩

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Tame Rigidity holds, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_finite_compression_entrance.tame_rigidity_r`). -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.tame_rigidity_r : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.tame_rigidity_r :=
  Classicism.Map.Models.symmetric_finite_compression_entrance.tame_rigidity_r

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Rigid Power holds, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_finite_compression_entrance.rigid_power_r`). -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.rigid_power_r : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.rigid_power_r :=
  Classicism.Map.Models.symmetric_finite_compression_entrance.rigid_power_r

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Weakly Rigid Power fails, by its member's certificate, on the same model (`Classicism.Map.Models.symmetric_finite_compression_entrance.weakly_rigid_power_r`). -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.weakly_rigid_power_r : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.weakly_rigid_power_r :=
  Classicism.Map.Models.symmetric_finite_compression_entrance.weakly_rigid_power_r

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.transposable)⟩

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.infinitelyManyIndividuals)⟩

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.separable)⟩

/-- `symmetric-finite-compression-entrance-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_finite_compression_entrance_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_finite_compression_entrance_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.FiniteCompression.base Classicism.Meta.Intensional.FiniteCompression.A) (Classicism.Meta.Intensional.FiniteCompression.hullConditions)⟩

/-- `symmetric-recurrent-colours`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_recurrent_colours.relational_choice_r : Statements.Models.symmetric_recurrent_colours.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_transposable)⟩

/-- `symmetric-recurrent-colours`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_recurrent_colours.axiom_of_infinity_e : Statements.Models.symmetric_recurrent_colours.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_infinitelyManyIndividuals)⟩

/-- `symmetric-recurrent-colours`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_recurrent_colours.axiom_of_infinity_t : Statements.Models.symmetric_recurrent_colours.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_separable)⟩

/-- `symmetric-recurrent-colours`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_recurrent_colours.barcan_r : Statements.Models.symmetric_recurrent_colours.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-recurrent-colours`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_recurrent_colours.boolean_completeness_r : Statements.Models.symmetric_recurrent_colours.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_hullConditions)⟩

/-- `symmetric-recurrent-colours`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_recurrent_colours.independence_signature_r : Statements.Models.symmetric_recurrent_colours.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.SymIdeal.colourBase)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase)))⟩

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_recurrent_colours_sigma_independent_pair.relational_choice_r : Statements.Models.symmetric_recurrent_colours_sigma_independent_pair.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_transposable)⟩

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_e : Statements.Models.symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_infinitelyManyIndividuals)⟩

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Axiom of Infinity (type t) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-t`. -/
theorem symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_t : Statements.Models.symmetric_recurrent_colours_sigma_independent_pair.axiom_of_infinity_t :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_t.axiom_of_infinity_t (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_separable)⟩

/-- `symmetric-recurrent-colours-sigma-independent-pair`: BF holds, by `symmetric-ideally-full`'s argument `barcan-surjective`. -/
theorem symmetric_recurrent_colours_sigma_independent_pair.barcan_r : Statements.Models.symmetric_recurrent_colours_sigma_independent_pair.barcan_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.barcan_surjective.barcan_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_surjectiveArrows) (fun _ _ h => h)⟩

/-- `symmetric-recurrent-colours-sigma-independent-pair`: Boolean Completeness holds, by `symmetric-ideally-full`'s argument `boolean-completeness`. -/
theorem symmetric_recurrent_colours_sigma_independent_pair.boolean_completeness_r : Statements.Models.symmetric_recurrent_colours_sigma_independent_pair.boolean_completeness_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.SymIdeal.colourBase), Classicism.Map.Arguments.symmetric_ideally_full.boolean_completeness.boolean_completeness_r (Classicism.Meta.Intensional.SymIdeal.colourBase) (Classicism.Meta.Intensional.SymIdeal.colour_hullConditions)⟩

/-- `symmetric-old-new-individuals`: Relational Choice fails, by `symmetric-ideally-full`'s argument `relational-choice`. -/
theorem symmetric_old_new_individuals.relational_choice_r : Statements.Models.symmetric_old_new_individuals.relational_choice_r :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base), Classicism.Map.Arguments.symmetric_ideally_full.relational_choice.relational_choice_r (Classicism.Meta.Intensional.OldNew.base) (Classicism.Meta.Intensional.OldNew.transposable)⟩

/-- `symmetric-old-new-individuals`: Axiom of Infinity (type e) holds, by `symmetric-ideally-full`'s argument `axiom-of-infinity-e`. -/
theorem symmetric_old_new_individuals.axiom_of_infinity_e : Statements.Models.symmetric_old_new_individuals.axiom_of_infinity_e :=
  ⟨Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base), Classicism.Map.Arguments.symmetric_ideally_full.axiom_of_infinity_e.axiom_of_infinity_e (Classicism.Meta.Intensional.OldNew.base) (Classicism.Meta.Intensional.OldNew.infinitelyManyIndividuals)⟩

/-- `symmetric-old-new-individuals`: Independence (signature Σ) fails, by the argument `sigma-top`. -/
theorem symmetric_old_new_individuals.independence_signature_r : Statements.Models.symmetric_old_new_individuals.independence_signature_r :=
  ⟨Classicism.Meta.Signature.sigmaTop_admitted, Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base)), Classicism.Map.Arguments.sigma_top.independence_signature_r (Classicism.Meta.Intensional.Premodel.withTop (Classicism.Meta.Intensional.SymBase.model (Classicism.Meta.Intensional.OldNew.base)) (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base))) (Classicism.Meta.Intensional.Premodel.withTop_isModel (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base))) (Classicism.Meta.Signature.sigmaTop_admitted) (Classicism.Meta.Intensional.Premodel.withTop_sigmaTop (Classicism.Meta.Intensional.SymBase.model_isModel (Classicism.Meta.Intensional.OldNew.base)))⟩

end Classicism.Map.Models
