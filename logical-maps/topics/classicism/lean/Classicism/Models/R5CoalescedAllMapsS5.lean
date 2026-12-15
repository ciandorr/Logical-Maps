import Classicism.Coalesced.SumData
import Classicism.Models.SymmetricFull
import Classicism.Models.SmallFull.Infinite

/-!
# `coalesced-all-maps-and-countable-s5-root`

The map's member `coalesced-all-maps-and-countable-s5-root` of the group `coalesced-sums`: Appendix E's
coalesced sum (Definition E.2: distinguished arrows, the fullest root domains) of two components,
`A`, the model of `symmetry-constrained-full-all-maps` (`SymFull.model SymFull.allMaps`), and `B`,
the model of `full-infinite-s5` with `W = ℕ` and a single individual (`SmallFull.s5Model`), each
evaluated at its root. The root's individuals are the natural numbers, sent by the distinguished
arrows into `A` and `B` by fixed maps (here constant ones, `pointAtom`). The model is of the pure
language; the record's `sigma: top` is supplied by the topic's relative model.

As group data (`R5AllMapsS5.data`, through `SumData.ofDistinguished`) it meets `distinguished-arrows`,
`fullest-domains` and `free-root-component`, and the actual world is isolated
(`SumData.actualWorldIsolated_of`, the root having only its identity loop).

cloud/r5-coalesced-symmetric (12 December 2026); Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Coalesced.R5AllMapsS5

open CategoryTheory Classicism.Meta.Intensional

/-- The components' categories: the all-maps model's and the countable S5 model's. -/
abbrev Cat : Bool → Type
  | false => SymFull.allMaps.cat.Ob
  | true => SmallFull.S5

instance instCat : ∀ k, SmallCategory (Cat k)
  | false => inferInstanceAs (SmallCategory SymFull.allMaps.cat.Ob)
  | true => inferInstanceAs (SmallCategory SmallFull.S5)

/-- The components: `A` (`false`) and `B` (`true`). -/
noncomputable abbrev comp : ∀ k, Premodel Signature.pure (Cat k)
  | false => SymFull.model SymFull.allMaps
  | true => SmallFull.s5Model

theorem comp_isModel : ∀ k, (comp k).IsModel
  | false => SymFull.model_isModel _
  | true => FullActionModels.unitModel_isModel _

/-- **The coalesced sum as group data**: the root individuals `ℕ`, carried to fixed individuals
of the components. -/
noncomputable abbrev data : SumData :=
  SumData.ofDistinguished comp
    (pointAtom comp .e ℕ fun k _ => Classical.choice ((comp k).nonempty_e _))
    (fun i => productAtom comp (.var i)) ⟨(0 : ℕ)⟩ (fun c => c.elim) (fun c => c.elim) comp_isModel

theorem data_distinguished : data.DistinguishedArrows :=
  SumData.distinguishedArrows_ofDistinguished _ _

theorem data_free : data.FreeRootComponent :=
  SumData.freeRootComponent_ofDistinguished _ _

theorem data_fullest : data.FullestDomains :=
  SumData.fullestDomains_ofDistinguished _ _

theorem data_isolated : data.model.ActualWorldIsolated :=
  SumData.actualWorldIsolated_of data_free fun _ => rfl

end Classicism.Meta.Coalesced.R5AllMapsS5
