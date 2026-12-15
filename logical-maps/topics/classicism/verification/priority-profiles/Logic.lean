import Exponential

/-! Classical logical constants in arbitrary contexts. The terminal factor
after the last argument is the domain of the empty tuple. -/
namespace Priority
variable {G A B : Space}

abbrev Formula (G : Space) := Hom G (rel Space.one)

def Truth (p : Formula G) (g : G.Dom) : Prop :=
  extn (A := Space.one) (p.val g) ()

def constRel (G A : Space) (p : A.Dom → Prop) : Hom G (rel A) :=
  realize (G := G) (A := A) (fun _ => p)

theorem constRel_raw (p : A.Dom → Prop) (x : G.Raw) :
    (constRel G A p).f x = Profile.const p := by
  apply Profile.ext
  intro w
  rfl

@[simp] theorem constRel_val (p : A.Dom → Prop) (g : G.Dom) :
    (constRel G A p).val g = uniform (A := A) p := by
  obtain ⟨x, rfl⟩ := G.cl.onto g
  rw [Hom.val_q, constRel_raw]
  rfl

theorem constRel_subst {D : Space} (p : A.Dom → Prop) (s : Hom D G) :
    (constRel G A p).comp s = constRel D A p := by
  apply Hom.ext_rel
  intro g
  rw [Hom.val_comp, constRel_val, constRel_val]

def unary (G A : Space) (p : A.Dom → Prop) : Hom G (rel (A.prod Space.one)) :=
  constRel G (A.prod Space.one) (fun z => p z.1)

def binary (G A B : Space) (p : A.Dom → B.Dom → Prop) :
    Hom G (rel (A.prod (B.prod Space.one))) :=
  constRel G (A.prod (B.prod Space.one)) (fun z => p z.1 z.2.1)

theorem truth_unary (f : A.Dom → Prop) (u : Hom G A) (g : G.Dom) :
    Truth (app (unary G A f) u) g ↔ f (u.val g) := by
  unfold Truth unary
  rw [app_val, constRel_val, ext_uniform]

theorem truth_binary (f : A.Dom → B.Dom → Prop) (u : Hom G A) (v : Hom G B) (g : G.Dom) :
    Truth (app (app (binary G A B f) u) v) g ↔ f (u.val g) (v.val g) := by
  unfold Truth binary
  rw [app_val, app_val, constRel_val, ext_uniform]

def verum (G : Space) : Formula G := constRel G Space.one (fun _ => True)

def negConst (G : Space) :=
  unary G (rel Space.one) (fun p => ¬ extn (A := Space.one) p ())

def andConst (G : Space) :=
  binary G (rel Space.one) (rel Space.one)
    (fun p q => extn (A := Space.one) p () ∧ extn (A := Space.one) q ())

def orConst (G : Space) :=
  binary G (rel Space.one) (rel Space.one)
    (fun p q => extn (A := Space.one) p () ∨ extn (A := Space.one) q ())

def eqConst (G A : Space) := binary G A A Eq

def allConst (G A : Space) :=
  unary G (rel (A.prod Space.one))
    (fun F => ∀ a : A.Dom, extn (A := A.prod Space.one) F (a, ()))

def exConst (G A : Space) :=
  unary G (rel (A.prod Space.one))
    (fun F => ∃ a : A.Dom, extn (A := A.prod Space.one) F (a, ()))

@[simp] theorem truth_verum (g : G.Dom) : Truth (verum G) g := by
  unfold Truth verum
  rw [constRel_val, ext_uniform]
  trivial

@[simp] theorem truth_neg (p : Formula G) (g : G.Dom) :
    Truth (app (negConst G) p) g ↔ ¬ Truth p g := by
  unfold negConst
  exact truth_unary _ p g

@[simp] theorem truth_and (p q : Formula G) (g : G.Dom) :
    Truth (app (app (andConst G) p) q) g ↔ Truth p g ∧ Truth q g := by
  unfold andConst
  exact truth_binary _ p q g

@[simp] theorem truth_or (p q : Formula G) (g : G.Dom) :
    Truth (app (app (orConst G) p) q) g ↔ Truth p g ∨ Truth q g := by
  unfold orConst
  exact truth_binary _ p q g

@[simp] theorem truth_eq (u v : Hom G A) (g : G.Dom) :
    Truth (app (app (eqConst G A) u) v) g ↔ u.val g = v.val g :=
  truth_binary Eq u v g

theorem truth_all (F : Hom G (rel (A.prod Space.one))) (g : G.Dom) :
    Truth (app (allConst G A) F) g ↔ ∀ a : A.Dom, extn (A := A.prod Space.one) (F.val g) (a, ()) := by
  unfold allConst
  exact truth_unary _ F g

theorem truth_ex (F : Hom G (rel (A.prod Space.one))) (g : G.Dom) :
    Truth (app (exConst G A) F) g ↔ ∃ a : A.Dom, extn (A := A.prod Space.one) (F.val g) (a, ()) := by
  unfold exConst
  exact truth_unary _ F g

@[simp] theorem truth_all_lam (p : Formula (G.prod A)) (g : G.Dom) :
    Truth (app (allConst G A) (lam p)) g ↔ ∀ a : A.Dom, Truth p (g, a) := by
  rw [truth_all, lam_val]
  rfl

@[simp] theorem truth_ex_lam (p : Formula (G.prod A)) (g : G.Dom) :
    Truth (app (exConst G A) (lam p)) g ↔ ∃ a : A.Dom, Truth p (g, a) := by
  rw [truth_ex, lam_val]
  rfl

def Necessary (p : Formula G) (g : G.Dom) : Prop := p.val g = (verum G).val g

noncomputable def box (p : Formula G) : Formula G :=
  app (app (eqConst G (rel Space.one)) p) (verum G)

theorem truth_box (p : Formula G) (g : G.Dom) : Truth (box p) g ↔ Necessary p g :=
  truth_eq p (verum G) g

-- A contextual truth function and its realized formula determine one another.
@[simp] theorem truth_realize (f : G.Dom → Prop) (g : G.Dom) :
    Truth (realize (G := G) (A := Space.one) (fun x _ => f x)) g ↔ f g := by
  unfold Truth
  rw [realize_val]

theorem realize_truth (p : Formula G) :
    realize (G := G) (A := Space.one) (fun g _ => Truth p g) = p := by
  apply Hom.ext_rel
  intro g
  rw [realize_val]
  rfl

theorem necessary_iff (p : Formula G) (g : G.Dom) :
    Necessary p g ↔
      (realize (G := G) (A := Space.one) (fun x _ => Truth p x)).val g =
        uniform (A := Space.one) (fun _ => True) := by
  unfold Necessary verum
  rw [constRel_val, realize_truth]

-- In the empty context the current output alone determines every residual.
theorem closed_profile (m : Hom Space.one (rel A)) :
    m.f () = Profile.const (extn (A := A) (m.val ())) := by
  have e : m = constRel Space.one A (extn (A := A) (m.val ())) := by
    apply Hom.ext_rel
    intro g
    rw [constRel_val, ext_uniform]
    rfl
  exact (congrArg (fun k : Hom Space.one (rel A) => k.f ()) e).trans (constRel_raw _ _)

theorem closed_necessary (p : Formula Space.one) (h : Truth p ()) : Necessary p () := by
  have e : p = verum Space.one := by
    apply Hom.ext_rel
    intro g
    funext z
    exact propext ⟨fun _ => truth_verum (G := Space.one) (), fun _ => h⟩
  unfold Necessary
  rw [e]

end Priority
