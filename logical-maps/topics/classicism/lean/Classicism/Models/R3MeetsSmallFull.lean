import Classicism.Models.R3Meets
import Classicism.Models.SmallFull

/-!
# `independent-pair` in the full models over `⟨a, b, c ∣ ac = bc⟩`

`full-monoid-ac-equals-bc` (and its variant with infinitely many fixed individuals): `p` the
arrows whose word ends in `c`, `q` those whose word ends in `a` (the last letter is well
defined, `ac = bc` preserving it); `k, k' := a, b` and `l, l' := c, b`. A word's last letter is
read off `SmallFull.ACBC.lastHom`, which sends it to the constant map at its last letter (and
the empty word to the identity).

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026 (branch
`cloud/r3-sigma-interpretations`).
-/

namespace Classicism.Meta.Intensional.R3

open CategoryTheory SmallFull

/-- The word ends in the letter `i`. -/
def acbcEnds (i : Fin 3) (g : ACBC) : Prop :=
  (ACBC.lastHom g).unop 0 = i ∧ (ACBC.lastHom g).unop 1 = i

theorem acbc_last_mul_gen (m : ACBC) (i n : Fin 3) :
    (ACBC.lastHom (m * PresentedMonoid.of acbcRel i)).unop n = i := by
  rw [map_mul, MulOpposite.unop_mul, ACBC.lastHom, PresentedMonoid.lift_of]
  rfl

theorem acbcEnds_mul_gen (m : ACBC) (i j : Fin 3) :
    acbcEnds j (m * PresentedMonoid.of acbcRel i) ↔ i = j := by
  unfold acbcEnds
  rw [acbc_last_mul_gen, acbc_last_mul_gen]
  exact and_self_iff

theorem acbcEnds_gen (i j : Fin 3) : acbcEnds j (PresentedMonoid.of acbcRel i) ↔ i = j := by
  simpa using acbcEnds_mul_gen 1 i j

/-- **`independent-pair`** in any model on the one-object category of `⟨a, b, c ∣ ac = bc⟩` that
has the propositions "the word ends in `c`" and "the word ends in `a`". -/
theorem acbc_independentPair {Sig : Signature} {A : Premodel Sig (SingleObj ACBC)}
    (hp : ∃ p, A.incl .t A.W₀ p = {t | acbcEnds 2 (MonoidModel.arrow t.2.2)})
    (hq : ∃ q, A.incl .t A.W₀ q = {t | acbcEnds 0 (MonoidModel.arrow t.2.2)}) : IndependentPair A :=
  independentPair_singleObj (acbcEnds 2) (acbcEnds 0) hp hq
    (PresentedMonoid.of acbcRel 2) (PresentedMonoid.of acbcRel 0)
    ((acbcEnds_gen 2 2).2 rfl) ((acbcEnds_gen 0 0).2 rfl)
    (fun g h2 h0 => absurd (h2.1.symm.trans h0.1) (by decide))
    (PresentedMonoid.of acbcRel 0) (PresentedMonoid.of acbcRel 1)
    (fun j => by rw [acbcEnds_mul_gen, acbcEnds_mul_gen]; decide)
    1 (by rw [one_mul, acbcEnds_gen]) (by rw [one_mul, acbcEnds_gen]; decide)
    (PresentedMonoid.of acbcRel 2) (PresentedMonoid.of acbcRel 1)
    (fun j => by rw [acbcEnds_mul_gen, acbcEnds_mul_gen]; decide)
    1 (by rw [one_mul, acbcEnds_gen]) (by rw [one_mul, acbcEnds_gen]; decide)

theorem acbcFull_independentPair : IndependentPair (MSet.model ACBC) :=
  acbc_independentPair (MSet.model_full _ .t _ _) (MSet.model_full _ .t _ _)

theorem acbcNat_independentPair : IndependentPair acbcNatModel :=
  acbc_independentPair (fullModel_full _ _ _ .t _ _) (fullModel_full _ _ _ .t _ _)

/-! ### Full models in general, and countably many sections -/

/-- **`independent-pair`** in a full model, from two sets of arrows out of the evaluation object
meeting its conditions. -/
@[elab_without_expected_type]
theorem independentPair_of_full {Sig : Signature} {C : Type} [SmallCategory C] {A : Premodel Sig C}
    (hF : A.Full) (P Q : Intension A.inner .t A.W₀) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (hPQ : Disjoint P Q)
    (hk : ∃ (V : C) (k k' : A.W₀ ⟶ V), Intension.map A.inner k P = Intension.map A.inner k' P ∧
      Intension.map A.inner k Q ≠ Intension.map A.inner k' Q)
    (hl : ∃ (V : C) (l l' : A.W₀ ⟶ V), Intension.map A.inner l Q = Intension.map A.inner l' Q ∧
      Intension.map A.inner l P ≠ Intension.map A.inner l' P) : IndependentPair A := by
  obtain ⟨p, hp⟩ := hF .t A.W₀ P
  obtain ⟨q, hq⟩ := hF .t A.W₀ Q
  exact ⟨p, q, hp ▸ hP, hq ▸ hQ, hp ▸ hq ▸ hPQ, hp ▸ hq ▸ hk, hp ▸ hq ▸ hl⟩

/-- The tuple of the section `fᵢ`. -/
def secPt (i : ℕ) : Tuple sectionsModel.inner .t Sections.r := ⟨Sections.s, PUnit.unit, secF i⟩

theorem secPt_eq (i i' : ℕ) : secPt i = secPt i' ↔ i = i' := by
  constructor
  · intro h
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2
  · rintro rfl; rfl

theorem sec_mem_r (i m : ℕ) (j : Sections.s ⟶ Sections.r) :
    (⟨Sections.r, PUnit.unit, j⟩ : Tuple sectionsModel.inner .t Sections.s) ∉
      Intension.map sectionsModel.inner (secF m) {secPt i} := by
  rw [Intension.mem_map, Set.mem_singleton_iff]
  intro h
  cases congrArg Sigma.fst h

theorem sec_mem_s (i m : ℕ) (x : Option ℕ) :
    (⟨Sections.s, PUnit.unit, (x : Sections.s ⟶ Sections.s)⟩ : Tuple sectionsModel.inner .t Sections.s) ∈
      Intension.map sectionsModel.inner (secF m) {secPt i} ↔
      (match x with | none => m | some k => k) = i := by
  rw [Intension.mem_map, Set.mem_singleton_iff]
  cases x
  · exact secPt_eq m i
  · exact secPt_eq _ i

theorem sec_alike (i m m' : ℕ) (hm : m ≠ i) (hm' : m' ≠ i) :
    Intension.map sectionsModel.inner (secF m) {secPt i} =
      Intension.map sectionsModel.inner (secF m') {secPt i} := by
  ext ⟨V, ⟨⟩, j⟩
  cases V with
  | r => exact iff_of_false (sec_mem_r i m j) (sec_mem_r i m' j)
  | s =>
    revert j
    intro (x : Option ℕ)
    rw [sec_mem_s, sec_mem_s]
    cases x
    · exact iff_of_false hm hm'
    · exact Iff.rfl

theorem sec_unlike (i m : ℕ) (hm : m ≠ i) :
    Intension.map sectionsModel.inner (secF m) {secPt i} ≠
      Intension.map sectionsModel.inner (secF i) {secPt i} := by
  intro e
  have := congrArg (fun S => (⟨Sections.s, PUnit.unit, ((none : Option ℕ) : Sections.s ⟶ Sections.s)⟩ :
    Tuple sectionsModel.inner .t Sections.s) ∈ S) e
  simp only [eq_iff_iff] at this
  rw [sec_mem_s, sec_mem_s] at this
  exact hm (this.2 rfl)

/-- `countably-many-sections`: `p := {f₀}`, `q := {f₁}`; `k, k' := f₂, f₁` transport `p` alike
(to `{e₀}`), while only `f₁` transports `q` to a proposition containing `1_s`; and
`l, l' := f₂, f₀`. -/
theorem sections_independentPair : IndependentPair sectionsModel :=
  independentPair_of_full sections_full {secPt 0} {secPt 1} ⟨_, rfl⟩ ⟨_, rfl⟩
    (Set.disjoint_singleton.2 fun h => absurd ((secPt_eq 0 1).1 h) (by decide))
    ⟨Sections.s, secF 2, secF 1, sec_alike 0 2 1 (by decide) (by decide), sec_unlike 1 2 (by decide)⟩
    ⟨Sections.s, secF 2, secF 0, sec_alike 1 2 0 (by decide) (by decide), sec_unlike 0 2 (by decide)⟩

/-! ### The countable terminal fan -/

theorem fan_root_lt_leaf : Fan.root < Fan.leaf 0 :=
  lt_of_le_of_ne (Or.inl rfl) (by decide)

/-- `countable-terminal-fan-new-individual`: `actuality-contingent`, the root seeing a leaf. -/
theorem fan_actualityContingent : ActualityContingent fanModel :=
  actualityContingent_of_full fan_full (order_nonidentity _ _ _ fan_root_lt_leaf)

/-- And `irreversible-arrow`: no arrow leads back from a leaf. -/
theorem fan_irreversibleArrow : IrreversibleArrow fanModel :=
  irreversibleArrow_of_full fan_full (order_unretracted _ _ _ fan_root_lt_leaf)

end Classicism.Meta.Intensional.R3
