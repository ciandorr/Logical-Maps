import Logic

/-! Semantic closure under the natural deduction rules of H and the
substitution rule of C. Terms here are morphisms in the direct model.
Each theorem checks a rule on interpretations. -/
namespace Priority
variable {G D A : Space}

def Satisfies (g : G.Dom) (Δ : List (Formula G)) : Prop :=
  ∀ p ∈ Δ, Truth p g

def Valid (Δ : List (Formula G)) (p : Formula G) : Prop :=
  ∀ g, Satisfies g Δ → Truth p g

def weakenHyps (A : Space) (Δ : List (Formula G)) : List (Formula (G.prod A)) :=
  Δ.map (fun p => p.comp (Hom.fst G A))

theorem truth_weaken (p : Formula G) (g : G.Dom) (a : A.Dom) :
    Truth (p.comp (Hom.fst G A)) (g, a) ↔ Truth p g := by
  unfold Truth
  erw [Hom.val_comp, Hom.val_fst]

theorem truth_app (F : Hom G (rel (A.prod Space.one))) (u : Hom G A) (g : G.Dom) :
    Truth (app F u) g ↔ extn (A := A.prod Space.one) (F.val g) (u.val g, ()) := by
  unfold Truth
  rw [app_val]

variable {Δ : List (Formula G)} {p q r : Formula G}

theorem Satisfies.cons {g : G.Dom} (h : Satisfies g Δ) (hp : Truth p g) :
    Satisfies g (p :: Δ) := by
  intro s hs
  rcases List.mem_cons.mp hs with e | e
  · exact e.symm ▸ hp
  · exact h s e

theorem Satisfies.weaken {g : G.Dom} (h : Satisfies g Δ) (a : A.Dom) :
    Satisfies (G := G.prod A) (g, a) (weakenHyps A Δ) := by
  intro s hs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  exact (truth_weaken (A := A) u g a).mpr (h u hu)

-- The fresh variable projects from the product of the empty context
-- and the singleton individual space.
noncomputable def existence_e : Formula Space.one :=
  let v := Hom.snd Space.one Space.one
  app (exConst Space.one Space.one)
    (lam (app (app (eqConst (Space.one.prod Space.one) Space.one) v) v))

theorem truth_existence_e : Truth existence_e () := by
  unfold existence_e
  exact (truth_ex_lam _ ()).mpr ⟨(), (truth_eq _ _ _).mpr rfl⟩

namespace Valid

theorem hyp (h : p ∈ Δ) : Valid Δ p := fun _ hd => hd _ h

-- Only a sentence already true in the model can be cited as an axiom.
theorem ax {a : Formula Space.one} (h : Truth a ()) :
    Valid Δ (a.comp (Hom.drop G)) := by
  intro g _
  unfold Truth
  rw [Hom.val_comp]
  exact h

theorem ax_e : Valid Δ (existence_e.comp (Hom.drop G)) := ax truth_existence_e

theorem andI (hp : Valid Δ p) (hq : Valid Δ q) :
    Valid Δ (app (app (andConst G) p) q) :=
  fun g h => (truth_and p q g).mpr ⟨hp g h, hq g h⟩

theorem andE₁ (hpq : Valid Δ (app (app (andConst G) p) q)) : Valid Δ p :=
  fun g h => ((truth_and p q g).mp (hpq g h)).1

theorem andE₂ (hpq : Valid Δ (app (app (andConst G) p) q)) : Valid Δ q :=
  fun g h => ((truth_and p q g).mp (hpq g h)).2

theorem orI₁ (hp : Valid Δ p) : Valid Δ (app (app (orConst G) p) q) :=
  fun g h => (truth_or p q g).mpr (.inl (hp g h))

theorem orI₂ (hq : Valid Δ q) : Valid Δ (app (app (orConst G) p) q) :=
  fun g h => (truth_or p q g).mpr (.inr (hq g h))

theorem orE (hpq : Valid Δ (app (app (orConst G) p) q))
    (left : Valid (p :: Δ) r) (right : Valid (q :: Δ) r) : Valid Δ r := by
  intro g h
  rcases (truth_or p q g).mp (hpq g h) with hp | hq
  · exact left g (h.cons hp)
  · exact right g (h.cons hq)

theorem notI (hq : Valid (p :: Δ) q) (hn : Valid (p :: Δ) (app (negConst G) q)) :
    Valid Δ (app (negConst G) p) := by
  intro g h
  apply (truth_neg p g).mpr
  intro hp
  exact (truth_neg q g).mp (hn g (h.cons hp)) (hq g (h.cons hp))

theorem notE (hp : Valid Δ p) (hn : Valid Δ (app (negConst G) p)) : Valid Δ q :=
  fun g h => False.elim ((truth_neg p g).mp (hn g h) (hp g h))

theorem em (p : Formula G) : Valid Δ (app (app (orConst G) p) (app (negConst G) p)) := by
  intro g _
  rw [truth_or, truth_neg]
  exact Classical.em _

variable {F : Hom G (rel (A.prod Space.one))}

theorem allE (hF : Valid Δ (app (allConst G A) F)) (u : Hom G A) : Valid Δ (app F u) :=
  fun g h => (truth_app F u g).mpr ((truth_all F g).mp (hF g h) (u.val g))

theorem allI {b : Formula (G.prod A)} (hb : Valid (weakenHyps A Δ) b) :
    Valid Δ (app (allConst G A) (lam b)) :=
  fun g h => (truth_all_lam b g).mpr (fun a => hb (g, a) (h.weaken (A := A) a))

theorem exI (u : Hom G A) (hu : Valid Δ (app F u)) : Valid Δ (app (exConst G A) F) :=
  fun g h => (truth_ex F g).mpr ⟨u.val g, (truth_app F u g).mp (hu g h)⟩

theorem exE (hF : Valid Δ (app (exConst G A) F))
    (hr : Valid (app (F.comp (Hom.fst G A)) (Hom.snd G A) :: weakenHyps A Δ)
      (r.comp (Hom.fst G A))) : Valid Δ r := by
  intro g h
  obtain ⟨a, ha⟩ := (truth_ex F g).mp (hF g h)
  apply (truth_weaken (A := A) r g a).mp
  apply hr (g, a)
  apply (h.weaken (A := A) a).cons
  erw [truth_app, Hom.val_comp, Hom.val_fst, Hom.val_snd]
  exact ha

theorem refl (u : Hom G A) : Valid Δ (app (app (eqConst G A) u) u) :=
  fun g _ => (truth_eq u u g).mpr rfl

theorem ll {u v : Hom G A} (F : Hom G (rel (A.prod Space.one)))
    (he : Valid Δ (app (app (eqConst G A) u) v)) (hu : Valid Δ (app F u)) :
    Valid Δ (app F v) := by
  intro g h
  rw [truth_app, ← (truth_eq u v g).mp (he g h)]
  exact (truth_app F u g).mp (hu g h)

-- Conversion is interpreted by equality of morphisms. In particular
-- beta and eta in Exponential.lean give equalities of this form.
theorem conv (hp : Valid Δ p) (e : p = q) : Valid Δ q := e ▸ hp

-- The two singleton premises have no side hypotheses. Equality is
-- recovered in the entire context of the hole, including bound variables.
theorem interderivable (hpq : Valid [p] q) (hqp : Valid [q] p) : p = q := by
  apply Hom.ext_rel
  intro g
  funext z
  have empty : Satisfies g ([] : List (Formula G)) := by simp [Satisfies]
  exact propext ⟨fun hp => hpq g (empty.cons hp), fun hq => hqp g (empty.cons hq)⟩

theorem subst {Γ : List (Formula D)} (C : Formula G → Formula D)
    (hpq : Valid [p] q) (hqp : Valid [q] p) (h : Valid Γ (C p)) : Valid Γ (C q) :=
  h.conv (congrArg C (interderivable hpq hqp))

end Valid
end Priority
