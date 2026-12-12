import Classicism.Models.R2Conditions
import Classicism.Models.L6Facts
import Classicism.Results.Other.R2Finite
import Classicism.Certified.L4
import Classicism.Semantics.Glued
import Classicism.Results.Arity

/-!
# Semantic facts behind the counting arguments (R2, 12 December 2026)

- `holds_finitude_of_finite`: where a type has finitely many entities, Finitude holds at it (the
  Axiom of Infinity fails, `not_holds_axInf_of_finite`, and Finitude's instance is its negand).
- `holdsAx_finitude`: with finitely many arrows and individuals everywhere, Finitude, in its list
  form (the map's principle), holds at every reachable object: every closed type is finite there
  (`finite_dom_of_finitelyMany`), and Finitude at single types gives the list form
  (`R2Finite.finitude_of_finitude_props.listEntails`).
- `holds_no_real`: under Finitude no real number structure is possible at any type
  (`Proofs.finitude_no_possible_real`, sound), so every instance of the Necessity of Second-Order
  Analysis holds vacuously.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace Premodel

/-- The Axiom of Infinity at `σ` is the negation of Finitude at `σ`. -/
theorem axInf_eq_neg_finitude (σ : Ty) : axInf σ = Term.neg (P.Finitude.quoted σ) := rfl

section Finitude

variable {C : Type} [SmallCategory C] {B : Premodel Signature.pure C} (M : B.IsModel)
include M


/-- **Where a type has finitely many entities, Finitude holds at it.** -/
theorem holds_finitude_of_finite {W : C} (h : B.W₀ ⟶ W) (σ : Ty) [Finite (B.Dom W σ)] :
    B.Holds h (P.Finitude.quoted σ) .nil := by
  have := not_holds_axInf_of_finite M h σ
  rwa [axInf_eq_neg_finitude, B.holds_neg M, not_not] at this

/-- **With finitely many arrows and individuals everywhere, Finitude holds**, in its list form: every
closed type is finite at the evaluation object (`finite_dom_of_finitelyMany`), so Finitude holds at
every single closed type, and that entails the list form
(`R2Finite.finitude_of_finitude_props.listEntails`). -/
theorem holdsAx_finitude (hA : B.FinitelyManyArrowsEverywhere)
    (hI : B.FinitelyManyIndividualsEverywhere) : B.HoldsAx P.Finitude.listSchema :=
  B.entails_holds M R2Finite.finitude_of_finitude_props.listEntails (by
    rintro _ ⟨σ, hσ, rfl⟩
    have := finite_dom_of_finitelyMany B hA hI σ hσ (𝟙 _)
    exact holds_finitude_of_finite M (𝟙 _) σ)

set_option maxHeartbeats 4000000 in
/-- **Under Finitude, the Necessity of Second-Order Analysis holds vacuously**: Finitude at the type
of the numbers counted at `σ` refutes the possibility of a real number structure at `σ`
(`R2Finite.finitude_no_possible_real_r2`, as in `finitude_entails_secondOrderAnalyticNecessitism`), so at
every world every real number structure satisfies every analytical sentence. -/
theorem holdsAx_nsoa_of_finitude (hF : B.HoldsAx P.Finitude.listSchema) :
    B.HoldsAx AxiomSet.necessityOfSecondOrderAnalysis := by
  rintro _ ⟨σ, hσ, A, rfl⟩
  have hF' : Theorem (Meta.C.axioms ∪ P.Finitude.listSchema)
      (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t))) :=
    P.Finitude.listSchema_entails_schema _ ⟨.rel (.arr (.rel (.arr σ .t)) .t),
      (show RTy.Closed (.arr (.rel (.arr σ .t)) .t) from
        ⟨show RTy.Closed (.arr σ .t) from ⟨hσ, trivial⟩, trivial⟩), rfl⟩
  have hD : Theorem (Meta.C.axioms ∪ P.Finitude.listSchema)
      (Term.imp (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t)))
        (Term.neg (Term.dia (Term.existsBlock (strTys σ) (realF σ))))) :=
    Theorem.ofCMinus (Derivable.conv (R2Finite.finitude_no_possible_real_r2.derivable σ) (Conv.of_nf 8 _ _ rfl))
  have hN : B.Holds (𝟙 _) (Term.neg (Term.dia (Term.existsBlock (strTys σ) (realF σ)))) .nil :=
    B.theoremWith_holds M hF (Theorem.mp hD hF')
  rw [B.holds_neg M, B.holds_dia M] at hN
  show B.Holds (𝟙 _) (analysisInstance σ A) .nil
  rw [analysisInstance, B.holds_disj M]
  left
  rw [B.holds_box M]
  intro V k
  rw [holds_forallBlock_tuple B M]
  intro xs
  exact (B.holds_imp M _ _ _ _).2 fun hR =>
    absurd ⟨V, k, (holds_existsBlock_tuple B M _ (strTys σ) _ _).2 ⟨xs, hR⟩⟩ hN

/-- An entailment carries holding at a world: soundness at the world's arrow. -/
theorem holds_at_of_entails {Ax₁ Ax₂ : AxiomSet Signature.pure} (e : Ax₁ ⟹ Ax₂) {W : C}
    (h : B.W₀ ⟶ W) (h₁ : ∀ a, Ax₁ a → B.Holds h a .nil) : ∀ a, Ax₂ a → B.Holds h a .nil :=
  fun a ha => B.sound M h (fun b hb => hb.elim (B.axioms_holds M h b) (h₁ b)) (e a ha) .nil
    (fun _ hq => nomatch hq)

end Finitude

end Premodel

end Classicism.Meta.Intensional

namespace Classicism.Meta.R2

open AxiomSet

set_option maxHeartbeats 4000000 in
/-- Finitude entails Second-Order Analytic Necessitism: the proof of
`finitude_entails_secondOrderAnalyticNecessitism` (`MapL4Analysis.lean`), repeated upstream of the
map's arguments with `R2Finite.finitude_no_possible_real_r2`. -/
theorem finitude_entails_soan :
    P.Finitude.listSchema ⟹ AxiomSet.secondOrderAnalyticNecessitism := by
  rintro a ⟨σ, hσ, n, _, rfl⟩
  have hF : Theorem (C.axioms ∪ P.Finitude.listSchema)
      (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t))) :=
    P.Finitude.listSchema_entails_schema _ ⟨.rel (.arr (.rel (.arr σ .t)) .t),
      (show RTy.Closed (.arr (.rel (.arr σ .t)) .t) from ⟨show RTy.Closed (.arr σ .t) from ⟨hσ, trivial⟩, trivial⟩), rfl⟩
  have hD : Theorem (C.axioms ∪ P.Finitude.listSchema)
      (Term.imp (P.Finitude.quoted (.rel (.arr (.rel (.arr σ .t)) .t)))
        (Term.neg (Term.dia (Term.existsBlock (strTys σ) (realF σ))))) :=
    Theorem.ofCMinus (Derivable.conv (R2Finite.finitude_no_possible_real_r2.derivable σ) (Conv.of_nf 8 _ _ rfl))
  exact Derivable.impI (Derivable.notE Derivable.hyp₀ (Derivable.weaken₁ (Theorem.mp hD hF)))

/-- Finitude entails the necessity of the finiteness of every relation
(`finitude-implies-necessary-finite-weak-inextensibility`, as in `MapL4.lean`). -/
theorem finitude_entails_nfwi :
    P.Finitude.listSchema ⟹ P.NecFiniteWeakInextensibility.listSchema :=
  Entails.trans P.Finitude.listSchema_entails_schema
    Proofs.finitude_implies_necessary_finite_weak_inextensibility.listEntails

end Classicism.Meta.R2
