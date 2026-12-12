import Classicism.Models.R1Conditions
import Classicism.Models.SymBase

/-!
# Models meeting `finitely-pinned-domains`

Branch `cloud/r1-arithmetic-models`, Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026.

- `SymBase.finitelyPinnedDomains`: **every symmetric ideally full model meets it**, with the
  individuals as the points: an element of a relational domain at the base is pinned down by a
  set in the base's ideal, which is finite (`SymBase.J_base`); and an intension pinned down by a
  finite set and symmetric under every symmetry of the domains is symmetric under the base's
  group, whose members are such symmetries (`SymBase.model_domSym`), so it is in the domain
  (`mem_range_symIncl`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace SymBase

theorem finitelyPinnedDomains (S : SymBase) : S.model.FinitelyPinnedDomains := by
  refine ⟨S.model.inner .e, fun ρ x => ?_, fun ρ F ⟨N, hN, hpin⟩ hsym => ?_⟩
  · obtain ⟨N, hN, hp⟩ := symIdeal_inner_finPinned (De := S.F.De) (G := S.G) (J := S.J)
      (W₀ := S.W₀) (nonempty_e := S.ne) (I := S.model.I) (.rel ρ) S.W₀ x
    refine ⟨N, S.J_base N hN, fun V h i ha => ?_⟩
    apply S.model.Incl_injective (.rel ρ) V
    rw [S.model.Incl_map, S.model.Incl_map]
    exact hp V h i ha
  · refine (mem_range_symIncl S.F.De S.G S.J ρ S.W₀ F).2 ⟨⟨N, S.J.finite hN, hpin⟩, ?_⟩
    intro V a k g hg ha
    exact hsym V g (fun ρ' y a' k' hy => S.model_domSym ρ' S.W₀ y V a' k' g hg hy) a k ha

end SymBase

end Classicism.Meta.Intensional
