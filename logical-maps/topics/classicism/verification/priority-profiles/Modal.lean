import Exponential

/-! Necessity is identity of a proposition with the tautology. All contextual
    formulas are realized over the entire domain at each shifted environment. -/
namespace Priority
noncomputable section

abbrev PropSpace := rel Space.one

def boxAt (G : Space) (p : G.Dom → Prop) (g : G.Dom) : Prop :=
  (realize (G := G) (A := Space.one) (fun x _ => p x)).val g =
    uniform (A := Space.one) (fun _ => True)

theorem boxAt_iff (G : Space) (p : G.Dom → Prop) (x : G.Raw) :
    boxAt G p (G.q x) ↔ OnTree (fun w => p (G.q (run G.d x w))) := by
  unfold boxAt
  rw [Hom.val_q]
  change Profile.proj (Profile.gen G.law (fun x (_ : Unit) => p (G.q x)) x) =
    Profile.proj (Profile.const (fun _ : Unit => True)) ↔ _
  rw [Profile.proj_eq]
  constructor
  · intro h; apply OnTree.mono h
    intro w e
    exact (congrFun e ()).mpr trivial
  · intro h; apply h.mono
    intro w hw
    exact funext fun _ => propext ⟨fun _ => trivial, fun _ => hw⟩

def incl (A : Space) (F X : (rel A).Dom) : Prop :=
  boxAt ((rel A).prod (rel A))
    (fun z => ∀ a, extn (A := A) z.1 a → extn (A := A) z.2 a) (F,X)

theorem incl_iff (A : Space) (F X : Profile (A.Dom → Prop)) :
    incl A (Profile.proj F) (Profile.proj X) ↔
    OnTree (fun w => ∀ a, F.read w a → X.read w a) := by
  unfold incl
  refine (boxAt_iff ((rel A).prod (rel A)) _ (F,X)).trans ?_
  apply iff_of_eq
  apply congrArg OnTree
  funext w
  erw [run_prod]
  change (∀ a, extn (A := A) ((rel A).q (run (rel A).d F w)) a →
    extn (A := A) ((rel A).q (run (rel A).d X w)) a) = _
  simp only [read_run]

def accepts (A : Space) (X : (rel A).Dom) (x : A.Dom) : Prop :=
  boxAt ((rel A).prod A) (fun z => extn (A := A) z.1 z.2) (X,x)

theorem accepts_iff (A : Space) (X : Profile (A.Dom → Prop)) (x : A.Raw) :
    accepts A (Profile.proj X) (A.q x) ↔
    OnTree (fun w => X.read w (A.q (run A.d x w))) := by
  unfold accepts
  refine (boxAt_iff ((rel A).prod A) _ (X,x)).trans ?_
  apply iff_of_eq
  apply congrArg OnTree
  funext w
  erw [run_prod]
  change extn (A := A) ((rel A).q (run (rel A).d X w))
    (A.q (run A.d x w)) = _
  simp only [read_run]

def WeaklyInextensible (A : Space) (F : (rel A).Dom) : Prop :=
  ∀ X : (rel A).Dom, (∀ a, extn (A := A) F a → accepts A X a) → incl A F X

end
end Priority
