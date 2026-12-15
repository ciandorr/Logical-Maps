import Space

/-! Context maps act on representatives and descend to classes. -/
namespace Priority

structure Hom (A B : Space) where
  f : A.Raw → B.Raw
  comm : ∀ (x : A.Raw) (l : Letter), f (A.d x l) = B.d (f x) l
  resp : ∀ x y, A.q x = A.q y → B.q (f x) = B.q (f y)

namespace Hom
variable {A B C : Space}

def id (A : Space) : Hom A A where
  f x := x
  comm _ _ := rfl
  resp _ _ h := h

def comp (g : Hom B C) (h : Hom A B) : Hom A C where
  f x := g.f (h.f x)
  comm x l := (congrArg g.f (h.comm x l)).trans (g.comm (h.f x) l)
  resp x y e := g.resp _ _ (h.resp x y e)

def pair (g : Hom A B) (h : Hom A C) : Hom A (B.prod C) where
  f x := (g.f x, h.f x)
  comm x l := Prod.ext (g.comm x l) (h.comm x l)
  resp x y e := Prod.ext (g.resp x y e) (h.resp x y e)

def fst (A B : Space) : Hom (A.prod B) A where
  f x := x.1
  comm _ _ := rfl
  resp _ _ e := congrArg (fun z : A.Dom × B.Dom => z.1) e

def snd (A B : Space) : Hom (A.prod B) B where
  f x := x.2
  comm _ _ := rfl
  resp _ _ e := congrArg (fun z : A.Dom × B.Dom => z.2) e

def drop (A : Space) : Hom A Space.one where
  f _ := ⟨⟩
  comm _ _ := rfl
  resp _ _ _ := rfl

theorem run_eq (g : Hom A B) (x : A.Raw) (w : Word) :
    g.f (run A.d x w) = run B.d (g.f x) w := by
  induction w with
  | root => rfl
  | snoc w l ih => rw [run, run, g.comm, ih]

noncomputable def val (g : Hom A B) (a : A.Dom) : B.Dom :=
  B.q (g.f (A.cl.onto a).choose)

theorem val_q (g : Hom A B) (x : A.Raw) : g.val (A.q x) = B.q (g.f x) :=
  g.resp _ x (A.cl.onto (A.q x)).choose_spec

@[simp] theorem val_id (A : Space) (a : A.Dom) : (id A).val a = a := by
  obtain ⟨x, rfl⟩ := A.cl.onto a
  exact (id A).val_q x

@[simp] theorem val_comp (g : Hom B C) (h : Hom A B) (a : A.Dom) :
    (g.comp h).val a = g.val (h.val a) := by
  obtain ⟨x, rfl⟩ := A.cl.onto a
  rw [val_q, val_q, val_q]
  rfl

@[simp] theorem val_pair (g : Hom A B) (h : Hom A C) (a : A.Dom) :
    (g.pair h).val a = (g.val a, h.val a) := by
  obtain ⟨x, rfl⟩ := A.cl.onto a
  rw [val_q, val_q, val_q]
  rfl

@[simp] theorem val_fst (A B : Space) (a : (A.prod B).Dom) :
    (fst A B).val a = a.1 := by
  obtain ⟨x, rfl⟩ := (A.prod B).cl.onto a
  exact (fst A B).val_q x

@[simp] theorem val_snd (A B : Space) (a : (A.prod B).Dom) :
    (snd A B).val a = a.2 := by
  obtain ⟨x, rfl⟩ := (A.prod B).cl.onto a
  exact (snd A B).val_q x

end Hom
end Priority
