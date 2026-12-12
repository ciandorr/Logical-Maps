import Classicism.Models.L6Conditions
import Classicism.Models.Henkin
import Classicism.Models.GluedFreeMonoid

/-!
# Models meeting the conditions of L6

The proofs named in the records' `lean.meets` (and the groups') for the conditions of
`Models/L6Conditions.lean` (12 December 2026, branch `cloud/l6-topic-arguments`). Each is short:
the work is in the general lemmas there.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace MonoidModel

variable (M : Type) [Monoid M] [MulAction M ℕ]

/-- The finite-support models have the individuals `ℕ` at their one object. -/
theorem infinitelyManyIndividualsEverywhere : (model M).InfinitelyManyIndividualsEverywhere :=
  fun _ => inferInstanceAs (Infinite ℕ)

end MonoidModel

namespace Henkin

/-- The Henkin model over `ℕ` has infinitely many individuals at its one object. -/
theorem nat_infinitelyManyIndividualsEverywhere : (model ℕ).InfinitelyManyIndividualsEverywhere :=
  fun _ => inferInstanceAs (Infinite ℕ)

/-- And the finite-extension properties, being extensionally full. -/
theorem finiteExtensionPropertiesEverywhere (D : Type) [Nonempty D] :
    (model D).FiniteExtensionPropertiesEverywhere :=
  (extFull D).finiteExtensionPropertiesEverywhere

end Henkin

namespace FreeMonoidMembers

/-- The thread individuals are infinitely many at the one object. -/
theorem thread_infinitely_many_individuals_everywhere :
    freeMonoidThread.model.InfinitelyManyIndividualsEverywhere :=
  fun _ => FreeObj.thread_infinite

theorem thread_infinitely_many_propositions_everywhere :
    freeMonoidThread.model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere thread_oneObject thread_infinitely_many_propositions

theorem singleton_infinitely_many_propositions_everywhere :
    freeMonoidSingleton.model.InfinitelyManyPropositionsEverywhere :=
  Premodel.InfinitelyManyPropositions.everywhere singleton_oneObject
    singleton_infinitely_many_propositions

end FreeMonoidMembers

end Classicism.Meta.Intensional
