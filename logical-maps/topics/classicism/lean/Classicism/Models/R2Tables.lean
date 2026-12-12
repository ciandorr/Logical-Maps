import Classicism.Models.R2Arrows
import Classicism.Models.SmallFull

/-!
# The conditions on arrows on a composition table (R2, 12 December 2026)

Decidable forms, on a composition table (`Models/SmallFull/Table.lean`), of the conditions of
`Models/R2Arrows.lean`, each with a lemma giving the condition for any model on the table's category
based at the given object. So a small model meets one of them by one kernel `decide`.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr (branch `cloud/r2-finite-counting`).
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

namespace SmallFull

namespace Table

variable (T : Table)

/-- The arrow `f` is fixed under post-composition only by the identity. -/
abbrev FreeT (f : Fin T.nArr) : Prop :=
  ∀ m, T.src m = T.tgt f → T.tgt m = T.tgt f → T.comp f m = f → m = T.ident (T.tgt f)

/-- `fixed-arrow` at `b`. -/
abbrev FixedT (b : Fin T.nObj) : Prop :=
  ∃ f m, T.src f = b ∧ T.src m = T.tgt f ∧ T.tgt m = T.tgt f ∧ T.comp f m = f ∧ m ≠ T.ident (T.tgt f)

/-- Every arrow out of `c` is free. -/
abbrev TrivialStabAt (c : Fin T.nObj) : Prop := ∀ f, T.src f = c → T.FreeT f

/-- Any two free arrows out of `c` are comparable. -/
abbrev ComparableFreeT (c : Fin T.nObj) : Prop :=
  ∀ f g, T.src f = c → T.src g = c → T.FreeT f → T.FreeT g →
    (∃ m, T.src m = T.tgt f ∧ T.tgt m = T.tgt g ∧ T.comp f m = g) ∨
      ∃ m, T.src m = T.tgt g ∧ T.tgt m = T.tgt f ∧ T.comp g m = f

/-- Every free arrow out of `c` factors through each arrow out of `c` in at most one way. -/
abbrev UniquelyFactoredFreeT (c : Fin T.nObj) : Prop :=
  ∀ h k, T.src h = c → T.src k = c → T.FreeT k → ∀ m m', T.src m = T.tgt h → T.src m' = T.tgt h →
    T.tgt m = T.tgt k → T.tgt m' = T.tgt k → T.comp h m = k → T.comp h m' = k → m = m'

/-- `free-nonepic-composite` at `b`. -/
abbrev FreeNonepicT (b : Fin T.nObj) : Prop :=
  ∃ h j j', T.src h = b ∧ T.src j = T.tgt h ∧ T.src j' = T.tgt h ∧ T.tgt j' = T.tgt j ∧ j ≠ j' ∧
    T.comp h j = T.comp h j' ∧ T.FreeT (T.comp h j)

/-- The arrow `f` is invertible. -/
abbrev IsoT (f : Fin T.nArr) : Prop :=
  ∃ g, T.src g = T.tgt f ∧ T.tgt g = T.src f ∧ T.comp f g = T.ident (T.src f) ∧
    T.comp g f = T.ident (T.tgt f)

/-- The identity is the only invertible arrow out of `c`. -/
abbrev TrivialIsoAt (c : Fin T.nObj) : Prop := ∀ f, T.src f = c → T.IsoT f → f = T.ident c

/-- Every arrow out of `c` with a retraction is invertible. -/
abbrev RetractedInvertibleAt (c : Fin T.nObj) : Prop :=
  ∀ f r, T.src f = c → T.src r = T.tgt f → T.tgt r = c → T.comp f r = T.ident c → T.IsoT f

/-- `noninvertible-retracted-arrow` at `b`. -/
abbrev NoninvertibleRetractedT (b : Fin T.nObj) : Prop :=
  ∃ f r, T.src f = b ∧ T.src r = T.tgt f ∧ T.tgt r = b ∧ T.comp f r = T.ident b ∧ ¬ T.IsoT f

/-- `nonidentity-isomorphism` at `b`. -/
abbrev NonidentityIsoT (b : Fin T.nObj) : Prop := ∃ f, T.src f = b ∧ T.IsoT f ∧ f ≠ T.ident b

/-- Every arrow out of `c` is an epimorphism. -/
abbrev EpicAt (c : Fin T.nObj) : Prop :=
  ∀ f m m', T.src f = c → T.src m = T.tgt f → T.src m' = T.tgt f → T.tgt m' = T.tgt m →
    T.comp f m = T.comp f m' → m = m'

end Table

namespace VTable

variable (T : VTable) {Sig : Signature}

/-- The arrow numbered `m`, from `U` to `U'`. -/
abbrev arr {U U' : T.Ob} (m : Fin T.nArr) (hs : T.src m = U) (ht : T.tgt m = U') : U ⟶ U' := ⟨m, hs, ht⟩

theorem freeArrow_of {V U : T.Ob} (k : V ⟶ U) (h : T.FreeT k.1) : Premodel.FreeArrow k := by
  intro m e
  apply Subtype.ext
  have hs : T.src m.1 = T.tgt k.1 := m.2.1.trans k.2.2.symm
  have ht : T.tgt m.1 = T.tgt k.1 := m.2.2.trans k.2.2.symm
  have := h m.1 hs ht (congrArg Subtype.val e)
  show m.1 = T.ident U
  rw [this, k.2.2]

theorem freeT_of {V U : T.Ob} (k : V ⟶ U) (h : Premodel.FreeArrow k) : T.FreeT k.1 := by
  intro m hs ht e
  have := h ⟨m, hs.trans k.2.2, ht.trans k.2.2⟩ (Subtype.ext e)
  rw [k.2.2]
  exact congrArg Subtype.val this

theorem isIso_of {V U : T.Ob} (k : V ⟶ U) (h : T.IsoT k.1) : IsIso k := by
  obtain ⟨g, hs, ht, e1, e2⟩ := h
  refine ⟨⟨⟨g, hs.trans k.2.2, ht.trans k.2.1⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · show T.comp k.1 g = T.ident V
    rw [e1, k.2.1]
  · show T.comp g k.1 = T.ident U
    rw [e2, k.2.2]

theorem isoT_of {V U : T.Ob} (k : V ⟶ U) (h : IsIso k) : T.IsoT k.1 := by
  refine ⟨(inv k).1, (inv k).2.1.trans k.2.2.symm, (inv k).2.2.trans k.2.1.symm, ?_, ?_⟩
  · have := congrArg Subtype.val (IsIso.hom_inv_id k)
    rw [k.2.1]; exact this
  · have := congrArg Subtype.val (IsIso.inv_hom_id k)
    rw [k.2.2]; exact this

variable (A : Premodel Sig T.Ob)

theorem fixedArrow (h : T.FixedT A.W₀) : A.FixedArrow := by
  obtain ⟨f, m, hf, hs, ht, e, hm⟩ := h
  exact ⟨T.tgt f, T.arr f hf rfl, T.arr m hs ht, Subtype.ext e,
    fun e' => hm (congrArg Subtype.val e')⟩

theorem trivialLeftStabilisersEverywhere (h : T.Everywhere T.TrivialStabAt A.W₀) :
    A.TrivialLeftStabilisersEverywhere := by
  intro V U hV k
  refine T.freeArrow_of k ?_
  exact T.everywhere (P := fun V => ∀ {U : T.Ob} (k : V ⟶ U), T.FreeT k.1)
    (fun c hc {U} k => hc k.1 k.2.1) h hV k

theorem comparableFreeAt {c : T.Ob} (h : T.ComparableFreeT c) : Premodel.ComparableFreeAt c := by
  intro U U' k k' hk hk'
  rcases h k.1 k'.1 k.2.1 k'.2.1 (T.freeT_of k hk) (T.freeT_of k' hk') with
    ⟨m, hs, ht, e⟩ | ⟨m, hs, ht, e⟩
  · exact Or.inl ⟨⟨m, hs.trans k.2.2, ht.trans k'.2.2⟩, Subtype.ext e⟩
  · exact Or.inr ⟨⟨m, hs.trans k'.2.2, ht.trans k.2.2⟩, Subtype.ext e⟩

theorem comparableFreeArrows (h : T.ComparableFreeT A.W₀) : A.ComparableFreeArrows :=
  T.comparableFreeAt h

theorem comparableFreeArrowsEverywhere (h : T.Everywhere T.ComparableFreeT A.W₀) :
    A.ComparableFreeArrowsEverywhere := fun {_} hV =>
  T.everywhere (P := fun V => Premodel.ComparableFreeAt V) (fun _ hc => T.comparableFreeAt hc) h hV

theorem uniquelyFactoredFreeAt {c : T.Ob} (h : T.UniquelyFactoredFreeT c) :
    Premodel.UniquelyFactoredFreeAt c := by
  intro U V' hh k hk m m' e e'
  apply Subtype.ext
  exact h hh.1 k.1 hh.2.1 k.2.1 (T.freeT_of k hk) m.1 m'.1 (m.2.1.trans hh.2.2.symm)
    (m'.2.1.trans hh.2.2.symm) (m.2.2.trans k.2.2.symm) (m'.2.2.trans k.2.2.symm)
    (congrArg Subtype.val e) (congrArg Subtype.val e')

theorem uniquelyFactoredFreeArrows (h : T.UniquelyFactoredFreeT A.W₀) :
    A.UniquelyFactoredFreeArrows :=
  T.uniquelyFactoredFreeAt h

theorem uniquelyFactoredFreeArrowsEverywhere (h : T.Everywhere T.UniquelyFactoredFreeT A.W₀) :
    A.UniquelyFactoredFreeArrowsEverywhere := fun {_} hV =>
  T.everywhere (P := fun V => Premodel.UniquelyFactoredFreeAt V) (fun _ hc => T.uniquelyFactoredFreeAt hc) h hV

theorem freeNonepicComposite (h : T.FreeNonepicT A.W₀) : A.FreeNonepicComposite := by
  obtain ⟨hh, j, j', hs, hj, hj', ht, hne, e, hf⟩ := h
  refine ⟨T.tgt hh, T.tgt j, T.arr hh hs rfl, T.arr j hj rfl, T.arr j' hj' ht, ?_, Subtype.ext e,
    T.freeArrow_of _ hf⟩
  exact fun e' => hne (congrArg Subtype.val e')

theorem trivialIsomorphismsEverywhere (h : T.Everywhere T.TrivialIsoAt A.W₀) :
    A.TrivialIsomorphismsEverywhere := by
  intro V U hV k hk
  have hP := T.everywhere (P := fun V => ∀ f, T.src f = V → T.IsoT f → f = T.ident V)
    (fun c hc => hc) h hV
  have e := hP k.1 k.2.1 (T.isoT_of k hk)
  have hU : U = V := k.2.2.symm.trans ((congrArg T.tgt e).trans ((T.valid.1 V).2))
  subst hU
  exact congrArg _ (Subtype.ext e)

theorem retractedArrowsInvertibleEverywhere (h : T.Everywhere T.RetractedInvertibleAt A.W₀) :
    A.RetractedArrowsInvertibleEverywhere := by
  intro V U hV k r e
  have hP := T.everywhere (P := fun V => T.RetractedInvertibleAt V) (fun c hc => hc) h hV
  exact T.isIso_of k (hP k.1 r.1 k.2.1 (r.2.1.trans k.2.2.symm) r.2.2 (congrArg Subtype.val e))

theorem noninvertibleRetractedArrow (h : T.NoninvertibleRetractedT A.W₀) :
    A.NoninvertibleRetractedArrow := by
  obtain ⟨f, r, hf, hs, ht, e, hn⟩ := h
  exact ⟨T.tgt f, T.arr f hf rfl, T.arr r hs ht, Subtype.ext e,
    fun hi => hn (T.isoT_of (T.arr f hf rfl) hi)⟩

theorem nonidentityIsomorphism (h : T.NonidentityIsoT A.W₀) : A.NonidentityIsomorphism := by
  obtain ⟨f, hf, hi, hne⟩ := h
  refine ⟨T.tgt f, T.arr f hf rfl, T.isIso_of _ hi, fun e => hne ?_⟩
  have := T.sigma_ext ⟨T.tgt f, T.arr f hf rfl⟩ ⟨A.W₀, 𝟙 A.W₀⟩
  exact (congrArg (fun x : Σ U : T.Ob, A.W₀ ⟶ U => x.2.1) e)

theorem relationallyEpicArrows (h : T.Everywhere T.EpicAt A.W₀) : A.RelationallyEpicArrows := by
  intro V U hV k
  have hP := T.everywhere (P := fun V => T.EpicAt V) (fun c hc => hc) h hV
  constructor
  intro Z m m' e
  apply Subtype.ext
  exact hP k.1 m.1 m'.1 k.2.1 (m.2.1.trans k.2.2.symm) (m'.2.1.trans k.2.2.symm)
    (m'.2.2.trans m.2.2.symm) (congrArg Subtype.val e)

end VTable

/-! ### The small full models of L3 -/

section Models

variable {Dfork : fork.Ob ⥤ Type} {nDfork : ∀ W : fork.Ob, Nonempty (Dfork.obj W)}
theorem r2_fork_trivStab : (fullModel Dfork ((0 : Fin 3) : fork.Ob) nDfork).TrivialLeftStabilisersEverywhere :=
  fork.trivialLeftStabilisersEverywhere _ (show fork.Everywhere fork.TrivialStabAt (0 : Fin 3) by decide)
theorem r2_fork_comparableFree : (fullModel Dfork ((0 : Fin 3) : fork.Ob) nDfork).ComparableFreeArrows :=
  fork.comparableFreeArrows _ (show fork.ComparableFreeT (0 : Fin 3) by decide)
theorem r2_fork_freeNonepic : (fullModel Dfork ((0 : Fin 3) : fork.Ob) nDfork).FreeNonepicComposite :=
  fork.freeNonepicComposite _ (show fork.FreeNonepicT (0 : Fin 3) by decide)
theorem r2_fork_retractedInv : (fullModel Dfork ((0 : Fin 3) : fork.Ob) nDfork).RetractedArrowsInvertibleEverywhere :=
  fork.retractedArrowsInvertibleEverywhere _ (show fork.Everywhere fork.RetractedInvertibleAt (0 : Fin 3) by decide)

variable {Ddiamond : diamond.Ob ⥤ Type} {nDdiamond : ∀ W : diamond.Ob, Nonempty (Ddiamond.obj W)}
theorem r2_diamond_trivStab : (fullModel Ddiamond ((0 : Fin 4) : diamond.Ob) nDdiamond).TrivialLeftStabilisersEverywhere :=
  diamond.trivialLeftStabilisersEverywhere _ (show diamond.Everywhere diamond.TrivialStabAt (0 : Fin 4) by decide)
theorem r2_diamond_retractedInv : (fullModel Ddiamond ((0 : Fin 4) : diamond.Ob) nDdiamond).RetractedArrowsInvertibleEverywhere :=
  diamond.retractedArrowsInvertibleEverywhere _ (show diamond.Everywhere diamond.RetractedInvertibleAt (0 : Fin 4) by decide)

variable {Dfolded : folded.Ob ⥤ Type} {nDfolded : ∀ W : folded.Ob, Nonempty (Dfolded.obj W)}
theorem r2_folded_fixed : (fullModel Dfolded ((0 : Fin 2) : folded.Ob) nDfolded).FixedArrow :=
  folded.fixedArrow _ (show folded.FixedT (0 : Fin 2) by decide)
theorem r2_folded_comparableFree : (fullModel Dfolded ((0 : Fin 2) : folded.Ob) nDfolded).ComparableFreeArrows :=
  folded.comparableFreeArrows _ (show folded.ComparableFreeT (0 : Fin 2) by decide)
theorem r2_folded_comparableFreeEv : (fullModel Dfolded ((0 : Fin 2) : folded.Ob) nDfolded).ComparableFreeArrowsEverywhere :=
  folded.comparableFreeArrowsEverywhere _ (show folded.Everywhere folded.ComparableFreeT (0 : Fin 2) by decide)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem r2_folded_uniqFactEv : (fullModel Dfolded ((0 : Fin 2) : folded.Ob) nDfolded).UniquelyFactoredFreeArrowsEverywhere :=
  folded.uniquelyFactoredFreeArrowsEverywhere _ (show folded.Everywhere folded.UniquelyFactoredFreeT (0 : Fin 2) by decide)
theorem r2_folded_retractedInv : (fullModel Dfolded ((0 : Fin 2) : folded.Ob) nDfolded).RetractedArrowsInvertibleEverywhere :=
  folded.retractedArrowsInvertibleEverywhere _ (show folded.Everywhere folded.RetractedInvertibleAt (0 : Fin 2) by decide)

variable {DinvExit : invExit.Ob ⥤ Type} {nDinvExit : ∀ W : invExit.Ob, Nonempty (DinvExit.obj W)}
theorem r2_invExit_comparableFree : (fullModel DinvExit ((0 : Fin 2) : invExit.Ob) nDinvExit).ComparableFreeArrows :=
  invExit.comparableFreeArrows _ (show invExit.ComparableFreeT (0 : Fin 2) by decide)
theorem r2_invExit_comparableFreeEv : (fullModel DinvExit ((0 : Fin 2) : invExit.Ob) nDinvExit).ComparableFreeArrowsEverywhere :=
  invExit.comparableFreeArrowsEverywhere _ (show invExit.Everywhere invExit.ComparableFreeT (0 : Fin 2) by decide)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem r2_invExit_uniqFactEv : (fullModel DinvExit ((0 : Fin 2) : invExit.Ob) nDinvExit).UniquelyFactoredFreeArrowsEverywhere :=
  invExit.uniquelyFactoredFreeArrowsEverywhere _ (show invExit.Everywhere invExit.UniquelyFactoredFreeT (0 : Fin 2) by decide)
theorem r2_invExit_retractedInv : (fullModel DinvExit ((0 : Fin 2) : invExit.Ob) nDinvExit).RetractedArrowsInvertibleEverywhere :=
  invExit.retractedArrowsInvertibleEverywhere _ (show invExit.Everywhere invExit.RetractedInvertibleAt (0 : Fin 2) by decide)
theorem r2_invExit_nonidIso : (fullModel DinvExit ((0 : Fin 2) : invExit.Ob) nDinvExit).NonidentityIsomorphism :=
  invExit.nonidentityIsomorphism _ (show invExit.NonidentityIsoT (0 : Fin 2) by decide)

variable {DretractT : retractT.Ob ⥤ Type} {nDretractT : ∀ W : retractT.Ob, Nonempty (DretractT.obj W)}
theorem r2_retractT_fixed : (fullModel DretractT ((1 : Fin 2) : retractT.Ob) nDretractT).FixedArrow :=
  retractT.fixedArrow _ (show retractT.FixedT (1 : Fin 2) by decide)
theorem r2_retractT_comparableFree : (fullModel DretractT ((1 : Fin 2) : retractT.Ob) nDretractT).ComparableFreeArrows :=
  retractT.comparableFreeArrows _ (show retractT.ComparableFreeT (1 : Fin 2) by decide)
theorem r2_retractT_comparableFreeEv : (fullModel DretractT ((1 : Fin 2) : retractT.Ob) nDretractT).ComparableFreeArrowsEverywhere :=
  retractT.comparableFreeArrowsEverywhere _ (show retractT.Everywhere retractT.ComparableFreeT (1 : Fin 2) by decide)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem r2_retractT_uniqFactEv : (fullModel DretractT ((1 : Fin 2) : retractT.Ob) nDretractT).UniquelyFactoredFreeArrowsEverywhere :=
  retractT.uniquelyFactoredFreeArrowsEverywhere _ (show retractT.Everywhere retractT.UniquelyFactoredFreeT (1 : Fin 2) by decide)
theorem r2_retractT_trivIsoEv : (fullModel DretractT ((1 : Fin 2) : retractT.Ob) nDretractT).TrivialIsomorphismsEverywhere :=
  retractT.trivialIsomorphismsEverywhere _ (show retractT.Everywhere retractT.TrivialIsoAt (1 : Fin 2) by decide)

end Models

end SmallFull

end Classicism.Meta.Intensional
