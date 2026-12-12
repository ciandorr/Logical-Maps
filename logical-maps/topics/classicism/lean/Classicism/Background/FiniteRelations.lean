import Classicism.Paper
import Classicism.Background.Necessity
import Classicism.Background.Arithmetic
import Classicism.Background.Rigidity

/-!
# Finite relations: subrelations, images, Dedekind finiteness, rigid representatives

Lemmas of the Background's `finite-subrelations-and-minimal-instances` and of the first part of
`internally-finite-rigid-power` (*finite rigid representatives*), at a single type `σ`; their
list forms (vectorized along `σ ↦ σ̄`) are the Background's statements at a tuple of types.
Added on branch `cloud/l4-older-results` (Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026).

* `finiteRel_subset`: every subproperty of a finite property is finite (part 1);
* `finiteCardinality_image`: a finite cardinality holding of `X` holds of its image under a map
  injective on `X`; with `finiteCardinality_subset`, **Dedekind finiteness** (`dedekind_finite`,
  part 2): no map injective on a finite `X` sends `X` into itself missing one of its instances;
* `finite_minimal_instance` (part 3): a finite property with an instance has a minimal one for
  any relation transitive and antisymmetric on it;
* `rigid_bot`, `rigid_union_singleton`: the empty property is rigid, and so is a rigid property
  with one entity adjoined; hence `finite_rigid_rep`, every finite property is coextensive with a
  rigid one, and `rigid_of_weaklyRigid_finite`, a weakly rigid finite property is rigid.

All are theorems of `C⁻`, under the gate.
-/

namespace Classicism
open Paper

section subrel
variable {σ : Type} [Ty σ]

/-- Part 1, by induction on the cardinality: every subproperty of a property counted by a
finite cardinality is finite. -/
theorem finiteRel_subset_aux (Z : (σ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ X : σ → Prop, Z X → ∀ Y : σ → Prop, (∀ u, Y u → X u) → FiniteRel Y :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧
      ∀ X : σ → Prop, Z X → ∀ Y : σ → Prop, (∀ u, Y u → X u) → FiniteRel Y)
    ⟨⟨finiteCardinality_zero, fun _ hX _ hY =>
        ⟨ZeroCard σ, finiteCardinality_zero, fun u hu => hX u (hY u hu)⟩⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun _ hX Y hY => hX.elim fun a hXa =>
       (em (Y a)).elim
         (fun hYa => (hV.2 _ hXa.2 (λ u ↦ Y u ∧ u ≠ a) (fun u hu => ⟨hY u hu.1, hu.2⟩)).elim
            fun W hW => ⟨SucCard W, finiteCardinality_suc W hW.1, ⟨a, hYa, hW.2⟩⟩)
         (fun hYa => hV.2 _ hXa.2 Y (fun u hu => ⟨hY u hu, fun e => hYa (e ▸ hu)⟩))⟩⟩).2

/-- **Subrelations of finite relations are finite.** -/
theorem finiteRel_subset (X Y : σ → Prop) (hX : FiniteRel X) (hY : ∀ u, Y u → X u) :
    FiniteRel Y :=
  hX.elim fun Z hZ => finiteRel_subset_aux Z hZ.1 X hZ.2 Y hY

/-- A property coextensive with a finite one is finite. -/
theorem finiteRel_coext (X Y : σ → Prop) (hX : FiniteRel X) (h : ∀ u, X u ↔ Y u) :
    FiniteRel Y :=
  finiteRel_subset X Y hX fun u hu => (h u).2 hu

/-- Part 3, by induction on the cardinality: a property counted by a finite cardinality and
with an instance has an instance minimal for any relation transitive and antisymmetric on it. -/
theorem finite_minimal_aux (Z : (σ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ (X : σ → Prop) (R : σ → σ → Prop), Z X →
      (∀ x y z, X x → X y → X z → R x y → R y z → R x z) →
      (∀ x y, X x → X y → R x y → R y x → x = y) →
      (∃ x, X x) → ∃ m, X m ∧ ∀ y, X y → R y m → y = m :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ (X : σ → Prop) (R : σ → σ → Prop), Z X →
      (∀ x y z, X x → X y → X z → R x y → R y z → R x z) →
      (∀ x y, X x → X y → R x y → R y x → x = y) →
      (∃ x, X x) → ∃ m, X m ∧ ∀ y, X y → R y m → y = m)
    ⟨⟨finiteCardinality_zero, fun _ _ hX _ _ ⟨x, hx⟩ => (hX x hx).elim⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X R hX htr hant _ => hX.elim fun a hXa =>
       (em (∃ x, X x ∧ x ≠ a)).elim
         (fun hne => (hV.2 (λ u ↦ X u ∧ u ≠ a) R hXa.2
             (fun x y z hx hy hz => htr x y z hx.1 hy.1 hz.1)
             (fun x y hx hy => hant x y hx.1 hy.1) hne).elim fun m hm =>
           (em (R a m)).elim
             (fun ham => ⟨a, hXa.1, fun y hy hya => (em (y = a)).elim id fun nya =>
                have hym : R y m := htr y a m hy hXa.1 hm.1.1 hya ham
                have e : y = m := hm.2 y ⟨hy, nya⟩ hym
                have hma : R m a := e ▸ hya
                (hm.1.2 (hant m a hm.1.1 hXa.1 hma ham)).elim⟩)
             (fun nam => ⟨m, hm.1.1, fun y hy hym => (em (y = a)).elim
               (fun e => (nam (e ▸ hym)).elim) fun nya => hm.2 y ⟨hy, nya⟩ hym⟩))
         (fun hno => ⟨a, hXa.1, fun y hy _ => (em (y = a)).elim id fun nya =>
           (hno ⟨y, hy, nya⟩).elim⟩)⟩⟩).2

/-- **Minimal instances** (part 3). -/
theorem finite_minimal_instance (X : σ → Prop) (R : σ → σ → Prop) (hX : FiniteRel X)
    (htr : ∀ x y z, X x → X y → X z → R x y → R y z → R x z)
    (hant : ∀ x y, X x → X y → R x y → R y x → x = y) (hi : ∃ x, X x) :
    ∃ m, X m ∧ ∀ y, X y → R y m → y = m :=
  hX.elim fun Z hZ => finite_minimal_aux Z hZ.1 X R hZ.2 htr hant hi

end subrel

section image
variable {τ : Type} [Rel τ]

/-- The image of `X` under `f`. -/
def ImageOf (f : τ → τ) (X : τ → Prop) : τ → Prop := λ y ↦ ∃ x, X x ∧ y = f x

/-- **A finite cardinality holding of `X` holds of its image under a map injective on `X`**,
by induction on the cardinality. -/
theorem finiteCardinality_image (Z : (τ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ (X : τ → Prop) (f : τ → τ), Z X → (∀ x y, X x → X y → f x = f y → x = y) →
      Z (ImageOf f X) :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ (X : τ → Prop) (f : τ → τ), Z X →
      (∀ x y, X x → X y → f x = f y → x = y) → Z (ImageOf f X))
    ⟨⟨finiteCardinality_zero, fun _ _ hX _ _ hu => hu.elim fun x hx => hX x hx.1⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X f hX hinj => hX.elim fun a hXa =>
       ⟨f a, ⟨a, hXa.1, rfl⟩, finiteCardinality_coext V hV.1 _ _
         (hV.2 (λ u ↦ X u ∧ u ≠ a) f hXa.2 (fun x y hx hy e => hinj x y hx.1 hy.1 e))
         (fun u => ⟨fun h => h.elim fun x hx =>
             ⟨⟨x, hx.1.1, hx.2⟩, fun e => hx.1.2 (hinj x a hx.1.1 hXa.1 (hx.2.symm.trans e))⟩,
           fun h => h.1.elim fun x hx =>
             ⟨x, ⟨hx.1, fun e => h.2 (hx.2.trans (congrArg f e))⟩, hx.2⟩⟩)⟩⟩⟩).2

/-- **Dedekind finiteness** (part 2): a map injective on a finite `X` that sends `X` into itself
reaches every instance of `X`. -/
theorem dedekind_finite (X : τ → Prop) (f : τ → τ) (hX : FiniteRel X)
    (hmap : ∀ x, X x → X (f x)) (hinj : ∀ x y, X x → X y → f x = f y → x = y)
    (a : τ) (ha : X a) : ∃ x, X x ∧ f x = a :=
  hX.elim fun Z hZ =>
    (finiteCardinality_subset Z hZ.1 X (ImageOf f X) hZ.2
      (finiteCardinality_image Z hZ.1 X f hZ.2 hinj)
      (fun u hu => hu.elim fun x hx => hx.2 ▸ hmap x hx.1) a ha).elim
      fun x hx => ⟨x, hx.1, hx.2.symm⟩

end image

section rigidRep
variable {σ : Type} [Ty σ]

/-- The empty property is weakly rigid. -/
theorem weaklyRigid_bot : WeaklyRigid (λ _ : σ ↦ False) :=
  ⟨fun _ h => h.elim, fun X _ => nec% (fun (x : σ) (h : False) => (h.elim : X x))⟩

/-- The empty property is rigid. -/
theorem rigid_bot : Rigid (λ _ : σ ↦ False) :=
  (rigid_iff_box_weaklyRigid _).2 (nec% (weaklyRigid_bot (σ := σ)))

/-- A weakly rigid property with one entity adjoined is weakly rigid: persistence distributes
over the union, by the Necessity of Identity for the new entity; and what is necessary of each
instance of the union is necessary of the instances of each part. -/
theorem weaklyRigid_union_singleton (G : σ → Prop) (y : σ) (hG : WeaklyRigid G) :
    WeaklyRigid (λ u ↦ G u ∨ u = y) :=
  ⟨fun u hu => hu.elim
      (fun g => modal_K _ _ (nec% (fun (h : G u) => (Or.inl h : G u ∨ u = y))) (hG.1 u g))
      (fun e => modal_K _ _ (nec% (fun (h : u = y) => (Or.inr h : G u ∨ u = y)))
        (necessity_of_identity u y e)),
   fun X hX => modal_K _ _ (modal_K _ _
     (nec% (fun (h₁ : ∀ u, G u → X u) (h₂ : X y) (u : σ) (hu : G u ∨ u = y) =>
       hu.elim (h₁ u) (fun e => e ▸ h₂)))
     (hG.2 X (fun u hu => hX u (Or.inl hu)))) (hX y (Or.inr rfl))⟩

/-- A rigid property with one entity adjoined is rigid. -/
theorem rigid_union_singleton (G : σ → Prop) (y : σ) (hG : Rigid G) :
    Rigid (λ u ↦ G u ∨ u = y) :=
  (rigid_iff_box_weaklyRigid _).2 (modal_K _ _ (nec% (weaklyRigid_union_singleton G y))
    ((rigid_iff_box_weaklyRigid _).1 hG))

/-- *Finite rigid representatives*, by induction on the cardinality: at zero the empty
property; at a successor, the representative of the rest with the removed entity adjoined. -/
theorem finite_rigid_rep_aux (Z : (σ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ X : σ → Prop, Z X → ∃ G : σ → Prop, Rigid G ∧ coext X G :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ X : σ → Prop, Z X → ∃ G : σ → Prop, Rigid G ∧ coext X G)
    ⟨⟨finiteCardinality_zero, fun _ hX =>
        ⟨λ _ ↦ False, rigid_bot, fun u => ⟨fun h => (hX u h).elim, fun h => h.elim⟩⟩⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X hX => hX.elim fun a hXa =>
       (hV.2 _ hXa.2).elim fun G hG =>
         ⟨λ u ↦ G u ∨ u = a, rigid_union_singleton G a hG.1, fun u =>
           ⟨fun hu => (em (u = a)).elim Or.inr (fun ne => Or.inl ((hG.2 u).1 ⟨hu, ne⟩)),
            fun hu => hu.elim (fun g => ((hG.2 u).2 g).1) (fun e => e ▸ hXa.1)⟩⟩⟩⟩).2

/-- **Every finite property is coextensive with a rigid one.** -/
theorem finite_rigid_rep (X : σ → Prop) (hX : FiniteRel X) :
    ∃ G : σ → Prop, Rigid G ∧ coext X G :=
  hX.elim fun Z hZ => finite_rigid_rep_aux Z hZ.1 X hZ.2

/-- **A weakly rigid finite property is rigid**: it is its rigid representative
(`eq_of_weaklyRigid_coext`). -/
theorem rigid_of_weaklyRigid_finite (F : σ → Prop) (hF : WeaklyRigid F) (hfin : FiniteRel F) :
    Rigid F :=
  (finite_rigid_rep F hfin).elim fun G hG =>
    (eq_of_weaklyRigid_coext hF (weaklyRigid_of_rigid hG.1) hG.2).symm ▸ hG.1

end rigidRep

section imageAlong
variable {σ τ : Type} [Ty σ] [Rel τ]

/-- The image of `X` along `g : σ → τ`. -/
def ImageAlong (g : σ → τ) (X : σ → Prop) : τ → Prop := λ y ↦ ∃ x, X x ∧ y = g x

/-- **A property whose image along a map injective on it is finite is finite**, by induction
on the cardinality of the image: the image of `X` less `a` is the image of `X` less `g a`. -/
theorem finiteRel_of_image_aux (g : σ → τ) (Z : (τ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ X : σ → Prop, Z (ImageAlong g X) → (∀ x y, X x → X y → g x = g y → x = y) →
      FiniteRel X :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ X : σ → Prop, Z (ImageAlong g X) →
      (∀ x y, X x → X y → g x = g y → x = y) → FiniteRel X)
    ⟨⟨finiteCardinality_zero, fun X hX _ =>
        ⟨ZeroCard σ, finiteCardinality_zero, fun u hu => hX (g u) ⟨u, hu, rfl⟩⟩⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X hX hinj => hX.elim fun b hb =>
       hb.1.elim fun a ha =>
         have hrest : FiniteRel (λ u ↦ X u ∧ u ≠ a) :=
           hV.2 _ (finiteCardinality_coext V hV.1 _ _ hb.2 fun u =>
             ⟨fun h => h.1.elim fun x hx =>
                ⟨x, ⟨hx.1, fun e => h.2 (hx.2.trans ((congrArg g e).trans ha.2.symm))⟩, hx.2⟩,
              fun h => h.elim fun x hx => ⟨⟨x, hx.1.1, hx.2⟩, fun e =>
                hx.1.2 (hinj x a hx.1.1 ha.1 (hx.2.symm.trans (e.trans ha.2)))⟩⟩)
             (fun x y hx hy e => hinj x y hx.1 hy.1 e)
         hrest.elim fun W hW => ⟨SucCard W, finiteCardinality_suc W hW.1, ⟨a, ha.1, hW.2⟩⟩⟩⟩).2

/-- The same, from the finiteness of the image. -/
theorem finiteRel_of_image (g : σ → τ) (X : σ → Prop) (hfin : FiniteRel (ImageAlong g X))
    (hinj : ∀ x y, X x → X y → g x = g y → x = y) : FiniteRel X :=
  hfin.elim fun Z hZ => finiteRel_of_image_aux g Z hZ.1 X hZ.2 hinj

end imageAlong

section relImage
variable {σ : Type} [Ty σ]

/-- The image of `X` under a relation `R`. -/
def RelImage (R : σ → σ → Prop) (X : σ → Prop) : σ → Prop := λ n ↦ ∃ m, X m ∧ R m n

/-- **A finite cardinality holding of `X` holds of its image under a relation functional and
injective on `X`**, by induction on the cardinality (`finiteCardinality_image` for a relation,
at any type). -/
theorem finiteCardinality_relImage (Z : (σ → Prop) → Prop) (hZ : FiniteCardinality Z) :
    ∀ (X : σ → Prop) (R : σ → σ → Prop), Z X →
      (∀ m, X m → ∃ n, R m n ∧ ∀ n', R m n' → n' = n) →
      (∀ m m' n, X m → X m' → R m n → R m' n → m = m') → Z (RelImage R X) :=
  (hZ (λ Z ↦ FiniteCardinality Z ∧ ∀ (X : σ → Prop) (R : σ → σ → Prop), Z X →
      (∀ m, X m → ∃ n, R m n ∧ ∀ n', R m n' → n' = n) →
      (∀ m m' n, X m → X m' → R m n → R m' n → m = m') → Z (RelImage R X))
    ⟨⟨finiteCardinality_zero, fun _ _ hX _ _ u hu => hu.elim fun m hm => hX m hm.1⟩,
     fun V hV => ⟨finiteCardinality_suc V hV.1, fun X R hX hfun hinj => hX.elim fun a hXa =>
       (hfun a hXa.1).elim fun b hb =>
         ⟨b, ⟨a, hXa.1, hb.1⟩, finiteCardinality_coext V hV.1 _ _
           (hV.2 (λ u ↦ X u ∧ u ≠ a) R hXa.2 (fun m hm => hfun m hm.1)
             (fun m m' n hm hm' => hinj m m' n hm.1 hm'.1))
           (fun n => ⟨fun h => h.elim fun m hm =>
               ⟨⟨m, hm.1.1, hm.2⟩, fun e => hm.1.2 (hinj m a n hm.1.1 hXa.1 hm.2 (e ▸ hb.1))⟩,
             fun h => h.1.elim fun m hm => ⟨m, ⟨hm.1, fun e => h.2 (hb.2 n (e ▸ hm.2))⟩, hm.2⟩⟩)⟩⟩⟩).2

/-- **Dedekind finiteness for a relation**: a relation functional and injective on a finite `X`,
sending `X` into itself, reaches every instance of `X`. -/
theorem dedekind_finite_rel (X : σ → Prop) (R : σ → σ → Prop) (hX : FiniteRel X)
    (hmap : ∀ m n, X m → R m n → X n) (hfun : ∀ m, X m → ∃ n, R m n ∧ ∀ n', R m n' → n' = n)
    (hinj : ∀ m m' n, X m → X m' → R m n → R m' n → m = m') (a : σ) (ha : X a) :
    ∃ m, X m ∧ R m a :=
  hX.elim fun Z hZ =>
    finiteCardinality_subset Z hZ.1 X (RelImage R X) hZ.2
      (finiteCardinality_relImage Z hZ.1 X R hZ.2 hfun hinj)
      (fun u hu => hu.elim fun m hm => hmap m u hm.1 hm.2) a ha

end relImage

end Classicism
