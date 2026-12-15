import Verdicts
import Curried
import Rules
import Atomless

/-! Main certificate for the priority profile model. This is a direct
interpretation of C. It does not assume that a single entrance is an arrow.
All tuple domains have a final empty-tuple factor, even at arity one. -/
namespace Priority
noncomputable section

mutual
  inductive ObjectType : Space → Prop where
    | individual : ObjectType Space.one
    | relation {A} : Arguments A → ObjectType (rel A)
  inductive Arguments : Space → Prop where
    | nil : Arguments Space.one
    | cons {A B} : ObjectType A → Arguments B → Arguments (A.prod B)
end

abbrev TArgs := PropSpace.prod Space.one
theorem t_instance : Arguments TArgs := .cons (.relation .nil) .nil

-- Pointwise definitions of connectives give the actual morphism by realize_truth.
def form (G : Space) (p : G.Dom → Prop) : Formula G :=
  realize (G := G) (A := Space.one) fun g _ => p g

theorem box_form (G : Space) (p : G.Dom → Prop) (g : G.Dom) :
    Truth (box (form G p)) g ↔ boxAt G p g := by
  rw [truth_box]
  unfold Necessary verum
  rw [constRel_val]
  rfl

theorem box_subst {G D : Space} (p : G.Dom → Prop) (s : Hom D G) (d : D.Dom) :
    boxAt D (fun y => p (s.val y)) d ↔ boxAt G p (s.val d) := by
  have eq : form D (fun y => p (s.val y)) = (form G p).comp s := by
    apply Hom.ext_rel
    intro y
    simp [form]
  change (form D _).val d = _ ↔ (form G _).val (s.val d) = _
  rw [eq, Hom.val_comp]

def weak (A : Space) : Formula (Space.one.prod (rel A)) :=
  let G := Space.one.prod (rel A)
  app (allConst G (rel A)) (lam (form (G.prod (rel A)) fun z =>
    (∀ x, extn (A := A) z.1.2 x → accepts A z.2 x) → incl A z.1.2 z.2))

theorem weak_truth (A : Space) (F : (rel A).Dom) :
    Truth (weak A) ((), F) ↔ WeaklyInextensible A F := by
  unfold weak
  dsimp only
  erw [truth_all_lam]
  apply forall_congr'
  intro X
  exact truth_realize (G := (Space.one.prod (rel A)).prod (rel A)) _ (((),F),X)

def fwi (A : Space) : Formula Space.one :=
  let G := Space.one.prod (rel A)
  let fin := form G fun z => Curried.FiniteRel A z.2
  app (allConst Space.one (rel A))
    (lam (app (app (orConst G) (app (negConst G) (weak A))) fin))

def finitude (A : Space) : Formula Space.one :=
  form Space.one fun _ => Curried.FiniteRel A (uniform (A := A) (fun _ => True))

theorem fwi_holds (A : Space) : Truth (fwi A) () := by
  unfold fwi
  dsimp only
  erw [truth_all_lam]
  intro F
  erw [truth_or, truth_neg, weak_truth]
  by_cases h : WeaklyInextensible A F
  · right
    exact (truth_realize (G := Space.one.prod (rel A)) (fun z => Curried.FiniteRel A z.2) ((),F)).mpr ((Curried.finiteRel_iff_unpadded A F).mpr
      (finite_weak_inextensibility A F h))
  · exact Or.inl h

theorem fails_t : ¬ Truth (finitude TArgs) () := by
  unfold finitude form
  erw [truth_realize, Curried.finiteRel_iff]
  intro h
  apply h
  refine infiniteExt_of_injective (fun j => (Profile.proj (mark j), ())) ?_
  intro i j e
  have eq := congrArg Prod.fst e
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact False.elim (mark_separates lt eq)
  · exact same
  · exact False.elim (mark_separates gt eq.symm)

-- The local and necessitated premises both hold. The conclusion already
-- fails for a single argument of type t. No model parameters remain.
theorem certificate :
    (∀ A, Arguments A → Truth (fwi A) () ∧ Truth (box (fwi A)) ()) ∧
    ¬ (∀ A, Arguments A → Truth (finitude A) ()) ∧
    ¬ Truth (finitude TArgs) () ∧ ¬ Actuality := by
  refine ⟨fun A _ => ⟨fwi_holds A, ?_⟩, fun h => fails_t (h _ t_instance), fails_t, not_actuality⟩
  exact (truth_box _ _).mpr (closed_necessary _ (fwi_holds A))

-- No finite selection of instances of either schema can give the conclusion
-- by a rule valid in the direct semantics.
theorem refutes_sequent (Δ : List (Formula Space.one))
    (prem : ∀ p ∈ Δ, ∃ A, Arguments A ∧ (p = fwi A ∨ p = box (fwi A))) :
    ¬ Valid Δ (finitude TArgs) := by
  intro h
  apply fails_t
  apply h
  intro p hp
  obtain ⟨A, hA, e | e⟩ := prem p hp
  · exact e.symm ▸ (certificate.1 A hA).1
  · exact e.symm ▸ (certificate.1 A hA).2

#print axioms Priority.certificate
#print axioms Priority.refutes_sequent
#print axioms Priority.Valid.subst
#print axioms Priority.beta
#print axioms Priority.eta
#print axioms Priority.logical_equivalence
end
end Priority
