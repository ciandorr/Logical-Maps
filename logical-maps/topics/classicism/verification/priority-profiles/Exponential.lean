import Profiles
import Morph

/-! Relational terms in a context. Realizing a current extension records
its value at every residual of a raw environment. -/
namespace Priority

variable {G D A B : Space}

def realize (p : G.Dom → A.Dom → Prop) : Hom G (rel A) where
  f := Profile.gen G.law (fun x => p (G.q x))
  comm x l := (Profile.step_gen G.law _ x l).symm
  resp x y e := by
    apply Profile.proj_eq.mpr
    exact (G.cl.same x y e).mono (fun _ h => congrArg p h)

@[simp] theorem realize_val (p : G.Dom → A.Dom → Prop) (g : G.Dom) :
    extn (A := A) ((realize (G := G) (A := A) p).val g) = p g := by
  obtain ⟨x, rfl⟩ := G.cl.onto g
  rw [Hom.val_q]
  rfl

-- Agreement at all assignments recovers the entire raw output at each
-- representative because a morphism commutes with every shift.
theorem Hom.ext_rel {m n : Hom G (rel A)}
    (h : ∀ g, extn (A := A) (m.val g) = extn (A := A) (n.val g)) : m = n := by
  suffices hf : m.f = n.f by
    cases m; cases n
    congr
  funext x
  apply Profile.ext
  intro w
  have eq := h (G.q (run G.d x w))
  rw [m.val_q, n.val_q, m.run_eq, n.run_eq] at eq
  exact (read_run (A := A) (m.f x) w).symm.trans
    (eq.trans (read_run (A := A) (n.f x) w))

noncomputable def lam (m : Hom (G.prod A) (rel B)) : Hom G (rel (A.prod B)) :=
  realize (G := G) (A := A.prod B) fun g z => extn (A := B) (m.val (g, z.1)) z.2

noncomputable def app (m : Hom G (rel (A.prod B))) (u : Hom G A) : Hom G (rel B) :=
  realize (G := G) (A := B) fun g b => extn (A := A.prod B) (m.val g) (u.val g, b)

@[simp] theorem lam_val (m : Hom (G.prod A) (rel B)) (g : G.Dom) :
    extn (A := A.prod B) ((lam m).val g) =
      fun z => extn (A := B) (m.val (g, z.1)) z.2 := by
  unfold lam
  rw [realize_val]

@[simp] theorem app_val (m : Hom G (rel (A.prod B))) (u : Hom G A) (g : G.Dom) :
    extn (A := B) ((app m u).val g) =
      fun b => extn (A := A.prod B) (m.val g) (u.val g, b) := by
  unfold app
  rw [realize_val]

theorem beta (m : Hom (G.prod A) (rel B)) (u : Hom G A) :
    app (lam m) u = m.comp ((Hom.id G).pair u) := by
  apply Hom.ext_rel
  intro g
  simp

theorem eta (m : Hom G (rel (A.prod B))) :
    lam (app (m.comp (Hom.fst G A)) (Hom.snd G A)) = m := by
  apply Hom.ext_rel
  intro g
  funext z
  rw [lam_val]
  dsimp only
  erw [app_val, Hom.val_comp, Hom.val_fst, Hom.val_snd]
  rfl

-- Extend a context substitution by leaving the new variable untouched.
def Hom.lift (s : Hom D G) (A : Space) : Hom (D.prod A) (G.prod A) :=
  (s.comp (Hom.fst D A)).pair (Hom.snd D A)

theorem app_subst (m : Hom G (rel (A.prod B))) (u : Hom G A) (s : Hom D G) :
    (app m u).comp s = app (m.comp s) (u.comp s) := by
  apply Hom.ext_rel
  intro g
  simp

theorem lam_subst (m : Hom (G.prod A) (rel B)) (s : Hom D G) :
    (lam m).comp s = lam (m.comp (s.lift A)) := by
  apply Hom.ext_rel
  intro g
  funext z
  rw [Hom.val_comp, lam_val, lam_val]
  dsimp only [Hom.lift]
  erw [Hom.val_comp, Hom.val_pair, Hom.val_comp, Hom.val_fst, Hom.val_snd]

-- The equivalence must hold under every assignment, including every
-- assignment of the variables that will be abstracted.
theorem logical_equivalence {p q : Hom (G.prod A) (rel Space.one)}
    (h : ∀ (g : G.Dom) (a : A.Dom),
      extn (A := Space.one) (p.val (g,a)) () ↔ extn (A := Space.one) (q.val (g,a)) ()) :
    lam p = lam q := by
  apply Hom.ext_rel
  intro g
  rw [lam_val, lam_val]
  funext z
  exact propext (h g z.1)

end Priority
