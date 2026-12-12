import Classicism.Background.FiniteRelations
import Classicism.Background.RigidityClosure
import Classicism.Background.Lattice

/-!
# Both canonical powers are rigid for a finite weakly rigid bound

The Background's lemma `internally-finite-rigid-power`, at a single type `σ` (its list form,
vectorized along `σ ↦ σ̄`, is the lemma at a tuple of types): for a weakly rigid `F^{σt}` with
`Finite(F)`, C proves `□Finite(F)` and the rigidity of `P(F) := λX. Rigid(X) ∧ X ≤ F`, and
`Q(F) := λX. WeaklyRigid(X) ∧ X ≤ F` is then `P(F)`. Added on branch `cloud/l4-older-results`
(Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026).

The proof is the Background's induction on the number counting `F`, with `F` universally
quantified and weakly rigid, proving `□Finite(F)` and `Rigid(P(F))` together:

* at zero, `F` is `⊥` as a whole intension by weak inextensibility, and `P(⊥)` is the
  haecceity of `⊥`;
* at a successor, `F = G ∨ H_a`, for `a` an instance and `G` a rigid representative of the
  rest; and `P(F)` is, as a whole intension, the union of `P(G)` and its direct image under
  `Y ↦ Y ∨ H_a` (`power_step`, a theorem of `C` necessitated, the case division made anew at
  each world), both rigid by the induction hypothesis and `direct_image_rigid`.
-/

namespace Classicism
open Paper Classicism.Rigidity

section finitePower
variable {σ : Type} [Ty σ]

/-- `P(F) := λX. Rigid(X) ∧ X ≤ F`, the rigid power of `F`. -/
def RigidPowerOf (F : σ → Prop) : (σ → Prop) → Prop := λ X ↦ Rigid X ∧ X ≤ F

/-- `X ↦ λu. Xu ∨ u = a`: adjoining `a`. -/
def AdjoinOp (a : σ) : (σ → Prop) → (σ → Prop) := λ X ↦ (λ u ↦ X u ∨ u = a)

/-- The union of two properties. -/
def UnionOf {α : Type} [Ty α] (A B : α → Prop) : α → Prop := λ x ↦ A x ∨ B x

/-- The union of two weakly rigid properties is weakly rigid. -/
theorem weaklyRigid_union {α : Type} [Ty α] (A B : α → Prop) (hA : WeaklyRigid A)
    (hB : WeaklyRigid B) : WeaklyRigid (UnionOf A B) :=
  ⟨fun x hx => hx.elim
      (fun h => modal_K _ _ (nec% (fun (h : A x) => (Or.inl h : A x ∨ B x))) (hA.1 x h))
      (fun h => modal_K _ _ (nec% (fun (h : B x) => (Or.inr h : A x ∨ B x))) (hB.1 x h)),
   fun X hX => modal_K _ _ (modal_K _ _
     (nec% (fun (h₁ : ∀ x, A x → X x) (h₂ : ∀ x, B x → X x) (x : α) (hx : A x ∨ B x) =>
       hx.elim (h₁ x) (h₂ x)))
     (hA.2 X (fun x hx => hX x (Or.inl hx)))) (hB.2 X (fun x hx => hX x (Or.inr hx)))⟩

/-- The union of two rigid properties is rigid. -/
theorem rigid_union {α : Type} [Ty α] (A B : α → Prop) (hA : Rigid A) (hB : Rigid B) :
    Rigid (UnionOf A B) :=
  (rigid_iff_box_weaklyRigid _).2 (modal_K _ _ (modal_K _ _
    (nec% (weaklyRigid_union A B)) ((rigid_iff_box_weaklyRigid _).1 hA))
    ((rigid_iff_box_weaklyRigid _).1 hB))

/-- The empty property is finite. -/
theorem finiteRel_bot : FiniteRel (λ _ : σ ↦ False) :=
  ⟨ZeroCard σ, finiteCardinality_zero, fun _ h => h⟩

/-- Adjoining one entity to a finite property leaves it finite. -/
theorem finiteRel_adjoin (G : σ → Prop) (a : σ) (hG : FiniteRel G) : FiniteRel (AdjoinOp a G) :=
  (em (G a)).elim
    (fun hGa => finiteRel_coext G _ hG fun u =>
      ⟨Or.inl, fun h => h.elim id (fun e => e ▸ hGa)⟩)
    (fun hGa => hG.elim fun Z hZ =>
      ⟨SucCard Z, finiteCardinality_suc Z hZ.1, finiteCardinality_add Z hZ.1 G a hZ.2 hGa⟩)

/-- A weakly rigid property with no instances is `⊥`. -/
theorem eq_bot_of_weaklyRigid_empty (F : σ → Prop) (hF : WeaklyRigid F) (h : ∀ u, ¬ F u) :
    F = Rel.bot (σ → Prop) :=
  le_antisymm_arrow F _ (le_of_box_incl (hF.2 _ fun u hu => (h u hu).elim)) (bot_le_arrow F)

/-- `P(⊥)` is the haecceity of `⊥`: a theorem of `C`, in coextension form. -/
theorem rigidPowerOf_bot_coext :
    ∀ X : σ → Prop, RigidPowerOf (Rel.bot (σ → Prop)) X ↔ X = Rel.bot (σ → Prop) :=
  fun X => ⟨fun h => le_antisymm_arrow X _ h.2 (bot_le_arrow X),
    fun e => by subst e; exact ⟨rigid_bot, le_refl_arrow_prop _⟩⟩

/-- **The step of the induction**, a theorem of `C`: where `G` is finite and rigid, the rigid
relations below `G ∨ H_a` are those below `G` and those of the form `Y ∨ H_a` with `Y` a rigid
relation below `G`. If `a` is not an instance of `X`, `X` is currently within `G`, so below it by
its weak inextensibility and `G`'s persistence. If it is, take a rigid representative `Y` of the
finite `X ∧ G`; then `Y ≤ X, G`, and the rigid `X` and `Y ∨ H_a` are coextensive, hence
identical. -/
theorem power_step (G : σ → Prop) (a : σ) (hfin : FiniteRel G) (hG : Rigid G) :
    ∀ X : σ → Prop, RigidPowerOf (AdjoinOp a G) X ↔
      UnionOf (RigidPowerOf G) (DirectImage (AdjoinOp a) (RigidPowerOf G)) X := fun X =>
  ⟨fun h =>
    have hsub : ∀ u, X u → G u ∨ u = a := incl_of_le_arrow X _ h.2
    (em (X a)).elim
      (fun hXa =>
        (finite_rigid_rep (λ u ↦ X u ∧ G u)
          (finiteRel_subset G _ hfin fun _ hu => hu.2)).elim fun Y hY =>
        have hYG : Y ≤ G := le_of_box_incl ((box_elim hY.1.2) G fun u hu =>
          box_elim hG.1 u ((hY.2 u).2 hu).2)
        have e : X = AdjoinOp a Y := eq_of_weaklyRigid_coext (weaklyRigid_of_rigid h.1)
          (weaklyRigid_of_rigid (rigid_union_singleton Y a hY.1)) fun u =>
            ⟨fun hu => (em (u = a)).elim Or.inr fun ne =>
                Or.inl ((hY.2 u).1 ⟨hu, (hsub u hu).elim id (fun e => (ne e).elim)⟩),
             fun hu => hu.elim (fun hy => ((hY.2 u).2 hy).1) (fun e => e ▸ hXa)⟩
        Or.inr ⟨Y, ⟨hY.1, hYG⟩, e⟩)
      (fun hXa => Or.inl ⟨h.1, le_of_box_incl ((box_elim h.1.2) G fun u hu =>
        box_elim hG.1 u ((hsub u hu).elim id (fun e => (hXa (e ▸ hu)).elim)))⟩),
   fun h => h.elim
    (fun h => ⟨h.1, le_trans_arrow X G _ h.2
      (le_of_box_incl (nec% (fun (u : σ) (hu : G u) => (Or.inl hu : G u ∨ u = a))))⟩)
    (fun h => h.elim fun Y hY => hY.2 ▸ ⟨rigid_union_singleton Y a hY.1.1,
      (le_iff _ _).2 (modal_K _ _
        (nec% (fun (k : ∀ u, Y u → G u) (u : σ) (hu : Y u ∨ u = a) =>
          (hu.elim (fun hy => Or.inl (k u hy)) Or.inr : G u ∨ u = a)))
        ((le_iff _ _).1 hY.1.2))⟩)⟩

/-- **The induction**, on the number counting `F`: `□Finite(F)` and `Rigid(P(F))` for every
weakly rigid `F` it counts. -/
theorem finite_power_aux (n : (σ → Prop) → Prop) (hn : FiniteCardinality n) :
    ∀ F : σ → Prop, WeaklyRigid F → n F → □ (FiniteRel F) ∧ Rigid (RigidPowerOf F) :=
  (hn (λ n ↦ FiniteCardinality n ∧
      ∀ F : σ → Prop, WeaklyRigid F → n F → □ (FiniteRel F) ∧ Rigid (RigidPowerOf F))
    ⟨⟨finiteCardinality_zero, fun F hF h0 => by
        have e : F = Rel.bot (σ → Prop) := eq_bot_of_weaklyRigid_empty F hF h0
        subst e
        have eP : RigidPowerOf (Rel.bot (σ → Prop)) = (λ X ↦ X = Rel.bot (σ → Prop)) :=
          intensionality _ _ (nec% (rigidPowerOf_bot_coext (σ := σ)))
        rw [eP]
        exact ⟨nec% (finiteRel_bot (σ := σ)), singleton_rigid _⟩⟩,
     fun m hm => ⟨finiteCardinality_suc m hm.1, fun F hF hS => hS.elim fun a hFa =>
       (finite_rigid_rep (λ u ↦ F u ∧ u ≠ a) ⟨m, hm.1, hFa.2⟩).elim fun G hG => by
         have hmG : m G := finiteCardinality_coext m hm.1 _ G hFa.2 hG.2
         have ih := hm.2 G (weaklyRigid_of_rigid hG.1) hmG
         have e : F = AdjoinOp a G := eq_of_weaklyRigid_coext hF
           (weaklyRigid_of_rigid (rigid_union_singleton G a hG.1)) fun u =>
             ⟨fun hu => (em (u = a)).elim Or.inr fun ne => Or.inl ((hG.2 u).1 ⟨hu, ne⟩),
              fun hu => hu.elim (fun g => ((hG.2 u).2 g).1) (fun e => e ▸ hFa.1)⟩
         subst e
         have eP : RigidPowerOf (AdjoinOp a G) =
             UnionOf (RigidPowerOf G) (DirectImage (AdjoinOp a) (RigidPowerOf G)) :=
           intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% (power_step G a)) ih.1)
             (rigid_necessary G hG.1))
         rw [eP]
         exact ⟨modal_K _ _ (nec% (finiteRel_adjoin G a)) ih.1,
           rigid_union _ _ ih.2 (direct_image_rigid _ _ ih.2)⟩⟩⟩).2

/-- **`internally-finite-rigid-power`**: a weakly rigid finite `F` is necessarily finite, and its
rigid power is rigid. -/
theorem finite_rigid_power (F : σ → Prop) (hF : WeaklyRigid F) (hfin : FiniteRel F) :
    □ (FiniteRel F) ∧ Rigid (λ X : σ → Prop ↦ Rigid X ∧ X ≤ F) :=
  hfin.elim fun n hn => finite_power_aux n hn.1 F hF hn.2

/-- Where `F` is finite, the weakly rigid relations below it are the rigid ones: each is finite,
and a weakly rigid finite relation is rigid. -/
theorem weakPower_coext (F : σ → Prop) (hfin : FiniteRel F) :
    ∀ X : σ → Prop, (WeaklyRigid X ∧ X ≤ F) ↔ (Rigid X ∧ X ≤ F) := fun X =>
  ⟨fun h => ⟨rigid_of_weaklyRigid_finite X h.1
      (finiteRel_subset F X hfin (incl_of_le_arrow X F h.2)), h.2⟩,
   fun h => ⟨weaklyRigid_of_rigid h.1, h.2⟩⟩

/-- **The weakly rigid power of a weakly rigid finite `F` is its rigid power**, and so rigid. -/
theorem finite_weakly_rigid_power (F : σ → Prop) (hF : WeaklyRigid F) (hfin : FiniteRel F) :
    Rigid (λ X : σ → Prop ↦ WeaklyRigid X ∧ X ≤ F) :=
  have h := finite_rigid_power F hF hfin
  have e : (λ X : σ → Prop ↦ WeaklyRigid X ∧ X ≤ F) = (λ X : σ → Prop ↦ Rigid X ∧ X ≤ F) :=
    intensionality _ _ (modal_K _ _ (nec% (weakPower_coext F)) h.1)
  e ▸ h.2

end finitePower

end Classicism
