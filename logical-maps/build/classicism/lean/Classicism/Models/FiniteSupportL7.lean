import Classicism.Models.Conditions
import Classicism.Coalesced.TransferBC

/-!
# The finite-support models on one object: conditions and verdicts of the group's arguments

The group `finite-support-one-object` (Appendix D's ideally full models over a monoid acting
faithfully on `ℕ`, `MonoidModel.model`). This module gives Lean predicates to more of the group's
conditions, each read on the monoid, and proves the semantic facts behind the group arguments
certified in `MapL7Arguments.lean` (12 December 2026, Claude Opus 5.5 (Anthropic), prompted by
Cian Dorr):

- `pinned-atoms` (`PinnedAtoms`): every nonempty finitely pinned proposition contains an arrow
  whose singleton is finitely pinned. Then **Atomicity holds at every relational type**
  (`holds_atomicity_of_pinnedAtoms`): below a nonzero relation `x` holding of `ā` at `g` is the
  singleton of `⟨ā, k⟩` for an arrow `k` of the proposition `{g | x ā holds at g}` with finitely
  pinned singleton, and that singleton is pinned down by whatever pins down `{k}`.
- `no-least-pinned-cover` (`NoLeastPinnedCover`): some family of finitely pinned propositions has
  no least finitely pinned superset of its union. Then **Boolean Completeness at `t` fails**
  (`not_bcT_of_noLeastPinnedCover`): a greatest lower bound of the property of being an upper
  bound of the family (pinned down by `∅`) would be such a least superset. The members meet the
  condition through `noLeastPinnedCover_of`: for every finite `N` an arrow agreeing on `N` with
  a member of the union whose values on some finite `N'` keep it, and every arrow agreeing with it
  there, out of the union.
- The **Axiom of Infinity at `e`** holds in every such model (`holds_axInf_e`): the individuals
  are `ℕ`, and the model is extensionally full.
-/

namespace Classicism.Meta.Intensional.MonoidModel

open CategoryTheory Premodel

variable {M : Type} [Monoid M] [MulAction M ℕ]

/-! ### Relations as sets of arguments and arrows -/

/-- Pinning, for an intension of any relational type, characterized: membership depends only on
the arrow's values on `N`. -/
theorem pinnedOR_iff {ρ : RTy} (N : Set ℕ) (p : Intension (model M).inner ρ (star M)) :
    (model M).PinnedO (.rel ρ) N p ↔
      ∀ g g' : M, (∀ x ∈ N, g • x = g' • x) → ∀ a : Args (model M).inner ρ (star M),
        ((⟨star M, a, (g : star M ⟶ star M)⟩ : Tuple (model M).inner ρ (star M)) ∈ p ↔
          (⟨star M, a, (g' : star M ⟶ star M)⟩ : Tuple (model M).inner ρ (star M)) ∈ p) := by
  constructor
  · intro hp g g' ha a
    exact mem_iff_of_pinnedR M hp ha a
  · intro H V h i ha
    obtain rfl : V = star M := Subsingleton.elim _ _
    simp only [Outer.map_rel]
    ext ⟨U, a, g⟩
    obtain rfl : U = star M := Subsingleton.elim _ _
    simp only [Intension.mem_map, SingleObj.comp_as_mul]
    exact H (arrow g * arrow h) (arrow g * arrow i) (fun x hx => by
      have hax : arrow h • x = arrow i • x := ha x hx
      rw [mul_smul, mul_smul, hax]) a

theorem tupR_inj {ρ : RTy} {a a' : Args (model M).inner ρ (star M)} {g g' : M} :
    (⟨star M, a, (g : star M ⟶ star M)⟩ : Tuple (model M).inner ρ (star M)) =
      ⟨star M, a', (g' : star M ⟶ star M)⟩ ↔ a = a' ∧ g = g' := by
  constructor
  · intro e
    obtain ⟨_, h⟩ := Sigma.mk.inj_iff.mp e
    have := Prod.mk.inj (eq_of_heq h)
    exact ⟨this.1, this.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The singleton of `⟨ā, k⟩` is pinned down by whatever pins down `{k}`. -/
theorem singletonR_pinned {ρ : RTy} {N : Set ℕ} {k : M}
    (hk : (model M).PinnedO (.rel .t) N ({tup k} : Prop' M)) (a : Args (model M).inner ρ (star M)) :
    (model M).PinnedO (.rel ρ) N
      ({⟨star M, a, (k : star M ⟶ star M)⟩} : Intension (model M).inner ρ (star M)) := by
  rw [pinnedOR_iff]
  intro g g' ha b
  have e := (pinnedO_iff N _).1 hk g g' ha
  simp only [Set.mem_singleton_iff, tupR_inj] at e ⊢
  have e' : g = k ↔ g' = k := by
    constructor
    · intro h; exact tup_injective (e.1 (by rw [h]))
    · intro h; exact tup_injective (e.2 (by rw [h]))
  rw [e']

/-! ### `pinned-atoms`, and Atomicity -/

variable (M) in
/-- `pinned-atoms`: every nonempty proposition (finitely pinned) contains an arrow whose singleton
is pinned down by a finite set. -/
def PinnedAtoms : Prop :=
  ∀ p : Prop' M, FinPinned' p → p.Nonempty → ∃ k : M, tup k ∈ p ∧ FinPinned' ({tup k} : Prop' M)

/-- The monoid's form of `pinned-atoms` (`Singletons`) gives it. -/
theorem pinnedAtoms_of_singletons (h : Singletons M) : PinnedAtoms M := by
  rintro p ⟨N, hN, hp⟩ ⟨t, ht⟩
  rw [tuple_eq t] at ht
  obtain ⟨k, hk, N', hN', hu⟩ := h (fun g => tup g ∈ p) ⟨N, hN, fun g g' ha => mem_iff_of_pinned hp ha⟩ _ ht
  exact ⟨k, hk, N', hN', singleton_pinned_of N' k hu⟩

/-- **Atomicity at `ρ`** in a model meeting `pinned-atoms`: below a nonzero relation is the
singleton of one of its tuples with an arrow whose singleton is finitely pinned. -/
theorem holds_atomicity_of_pinnedAtoms (hA : PinnedAtoms M) (ρ : RTy) :
    (model M).Holds (𝟙 (star M)) (P.Atomicity.quoted ρ) .nil := by
  have Mo : (model M).IsModel := MonoidModel.model_isModel M
  simp only [P.Atomicity.quoted, (model M).holds_forall Mo, (model M).holds_disj Mo,
    (model M).holds_exists Mo, (model M).holds_conj Mo, (model M).holds_neg Mo,
    (model M).holds_eq Mo, (model M).sem_orR Mo, sem_negR Mo, sem_var, IEnv.get]
  have e1 : ∀ S : Set (Tuple (model M).inner ρ (star M)), Sᶜ = S ∪ Sᶜ ↔ S = ∅ := fun S => by
    rw [Set.union_compl_self, Set.compl_univ_iff]
  intro x
  by_cases hx : (model M).incl ρ (star M) x = ∅
  · exact Or.inl ((e1 _).2 hx)
  · right
    obtain ⟨⟨U, a, g⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hx
    obtain rfl : U = star M := Subsingleton.elim _ _
    obtain ⟨N, hN, hxpin⟩ := Premodel.ideal_inner_finPinned (natAction M) (.rel ρ) (star M) x
    -- the proposition that `x` holds of `a`
    obtain ⟨k, hk, N', hN', hkpin⟩ := hA (ofPred fun g' : M =>
        (⟨star M, a, (g' : star M ⟶ star M)⟩ : Tuple (model M).inner ρ (star M)) ∈
          (model M).incl ρ (star M) x)
      ⟨N, hN, ofPred_pinned _ N fun g g' ha => (pinnedOR_iff N _).1 hxpin g g' ha a⟩
      ⟨tup (arrow g), hp⟩
    let p : Tuple (model M).inner ρ (star M) := ⟨star M, a, (k : star M ⟶ star M)⟩
    obtain ⟨y, hy⟩ := Premodel.ideal_pinned_inner (natAction M) ρ (star M) {p}
      ⟨N', hN', singletonR_pinned hkpin a⟩
    have hy' : (model M).incl ρ (star M) y = {p} := hy
    have e2 : ∀ S : Set (Tuple (model M).inner ρ (star M)), ({p} = S ∪ {p} ∧ ¬ S = {p}) ↔ S = ∅ :=
      fun S => by
        constructor
        · rintro ⟨h1, h2⟩
          have hs : S ⊆ {p} := Set.union_eq_right.1 h1.symm
          exact (Set.subset_singleton_iff_eq.1 hs).resolve_right h2
        · rintro rfl
          exact ⟨(Set.empty_union _).symm, fun e => Set.singleton_ne_empty p e.symm⟩
    refine ⟨y, fun z => ?_, ?_⟩
    · rw [hy', e1, e2]
      tauto
    · rw [hy']
      exact (Set.union_eq_right.2 (Set.singleton_subset_iff.2 (show p ∈ _ from hk))).symm

/-! ### `no-least-pinned-cover`, and Boolean Completeness at `t` -/

variable (M) in
/-- `no-least-pinned-cover`: some family `F` of (finitely pinned) propositions has no least
finitely pinned superset of its union. -/
def NoLeastPinnedCover : Prop :=
  ∃ F : Set (Prop' M), (∀ p ∈ F, FinPinned' p) ∧
    ¬ ∃ q : Prop' M, FinPinned' q ∧ ⋃₀ F ⊆ q ∧ ∀ q' : Prop' M, FinPinned' q' → ⋃₀ F ⊆ q' → q ⊆ q'

/-- The members' route to `no-least-pinned-cover`: for every finite `N` there is an arrow `h`
agreeing on `N` with a member of the union, and a finite `N'` such that no arrow agreeing with
`h` on `N'` is in the union. A least finitely pinned superset, pinned down by `N`, would contain
`h`, but the arrows not agreeing with `h` on `N'` form a finitely pinned superset without it. -/
theorem noLeastPinnedCover_of (F : Set (Prop' M)) (hF : ∀ p ∈ F, FinPinned' p)
    (H : ∀ N : Set ℕ, N.Finite → ∃ h : M, (∃ f : M, tup f ∈ ⋃₀ F ∧ ∀ x ∈ N, f • x = h • x) ∧
      ∃ N' : Set ℕ, N'.Finite ∧ ∀ g : M, (∀ x ∈ N', g • x = h • x) → tup g ∉ ⋃₀ F) :
    NoLeastPinnedCover M := by
  refine ⟨F, hF, ?_⟩
  rintro ⟨q, ⟨N, hN, hq⟩, hsub, hleast⟩
  obtain ⟨h, ⟨f, hf, hfh⟩, N', hN', hout⟩ := H N hN
  have hh : tup h ∈ q := (mem_iff_of_pinned hq hfh).1 (hsub hf)
  have hc := hleast (agreeSet N' h)ᶜ ⟨N', hN', PinnedO.compl (model M) (agreeSet_pinned N' h)⟩
    (fun t ht hag => by
      rw [tuple_eq t] at ht hag
      exact hout _ hag ht)
  exact hc hh fun _ _ => rfl

/-- **Boolean Completeness at `t` fails** where `no-least-pinned-cover` holds: the property of
being an upper bound of the family is pinned down by `∅`, and a greatest lower bound of it is
a least finitely pinned superset of the union. -/
theorem not_bcT_of_noLeastPinnedCover (hC : NoLeastPinnedCover M) :
    ¬ (model M).HoldsSentence P.BooleanCompletenessT.quoted := by
  have Mo : (model M).IsModel := MonoidModel.model_isModel M
  obtain ⟨F, hF, hno⟩ := hC
  intro H
  rw [Premodel.HoldsSentence, (model M).holds_bcT_iff Mo, (model M).holds_bc_iff Mo] at H
  let UB : Intension (model M).inner (.arr (.rel .t) .t) (star M) :=
    {t | ⋃₀ F ⊆ (model M).incl .t t.1 t.2.1.1}
  obtain ⟨X, hX⟩ := Premodel.ideal_pinned_inner (natAction M) (.arr (.rel .t) .t) (star M)
    UB ⟨∅, Set.finite_empty, fun _ _ _ _ => rfl⟩
  have hX' : (model M).incl _ (star M) X = UB := hX
  obtain ⟨y, hy⟩ := H X
  apply hno
  refine ⟨(model M).Incl _ (star M) y, finPinned'_Incl y, ?_, fun q' hq' hsub => ?_⟩
  · -- every member of the family is a lower bound, so lies below `y`
    rintro t ⟨p, hp, ht⟩
    obtain ⟨z, hz⟩ := exists_inner (hF p hp)
    have hzy := (hy z).1 fun u hu => by
      have hu' : _ ∈ UB := hX' ▸ hu
      show (model M).Incl _ (star M) z ⊆ (model M).Incl _ (star M) u
      rw [hz]
      exact fun t' ht' => hu' ⟨p, hp, ht'⟩
    exact hzy (by change t ∈ (model M).Incl _ (star M) z; rw [hz]; exact ht)
  · -- `y` lies below every upper bound
    obtain ⟨u, hu⟩ := exists_inner hq'
    have := (hy y).2 subset_rfl u (by
      show _ ∈ (model M).incl _ (star M) X
      rw [hX']
      show ⋃₀ F ⊆ (model M).Incl _ (star M) u
      rw [hu]; exact hsub)
    rw [← hu]; exact this

/-! ### `arrows-finitely-determined`, and Tame Rigidity -/

variable (M) in
/-- `arrows-finitely-determined`: every arrow other than the identity is finitely determined,
its singleton a proposition pinned down by a finite set. -/
def ArrowsFinitelyDetermined : Prop := ∀ k : M, k ≠ 1 → FinPinned' ({tup k} : Prop' M)

/-- The relation `B_N(E)`, for `E` the extension of `F` at the identity: along an arrow `g`, the
transports of members of `E` along arrows agreeing with `g` on `N`. It is pinned down by `N`. -/
abbrev hullN {ρ : RTy} (N : Set ℕ) (F : (model M).Dom (star M) (.rel ρ)) :
    Intension (model M).inner ρ (star M) :=
  {t | ∃ k' : M, (∀ y ∈ N, k' • y = arrow t.2.2 • y) ∧ ∃ x0 : Args (model M).inner ρ (star M),
    (⟨star M, x0, 𝟙 (star M)⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) F ∧
    (⟨star M, Args.map (model M).inner ρ (k' : star M ⟶ star M) x0,
      (arrow t.2.2 : star M ⟶ star M)⟩ : Tuple (model M).inner ρ (star M)) = t}

theorem hullN_pinned {ρ : RTy} (N : Set ℕ) (F : (model M).Dom (star M) (.rel ρ)) :
    (model M).PinnedO (.rel ρ) N (hullN N F) := by
  rw [pinnedOR_iff]
  intro g g' ha a
  simp only [Set.mem_ofPred_eq, tupR_inj, and_true]
  constructor
  · rintro ⟨k', hk', x0, h0, e⟩
    exact ⟨k', fun y hy => (hk' y hy).trans (ha y hy), x0, h0, e⟩
  · rintro ⟨k', hk', x0, h0, e⟩
    exact ⟨k', fun y hy => (hk' y hy).trans (ha y hy).symm, x0, h0, e⟩

/-- **A weakly rigid relation is the transport of its extension**, where the arrows other than
the identity are finitely determined: weak persistence gives one inclusion, and weak
inextensibility, tested against `hullN N F` for a finite `N` determining the arrow, the other. -/
theorem weaklyRigid_transport (hD : ArrowsFinitelyDetermined M) {ρ : RTy}
    (F : (model M).Dom (star M) (.rel ρ))
    (hWI : ∀ Z : (model M).Dom (star M) (.rel ρ),
      (∀ x : Args (model M).inner ρ (star M),
        (⟨star M, x, 𝟙 (star M)⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) F →
          ∀ (U : SingleObj M) (k : star M ⟶ U),
            (⟨U, Args.map (model M).inner ρ k x, k⟩ : Tuple (model M).inner ρ (star M)) ∈
              (model M).incl ρ (star M) Z) →
      ∀ {V : SingleObj M} (k : star M ⟶ V) (x : Args (model M).inner ρ V),
        (⟨V, x, k⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) F →
          (⟨V, x, k⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) Z)
    {V : SingleObj M} (k : star M ⟶ V) (x : Args (model M).inner ρ V)
    (hx : (⟨V, x, k⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) F) :
    ∃ x0 : Args (model M).inner ρ (star M),
      (⟨star M, x0, 𝟙 (star M)⟩ : Tuple (model M).inner ρ (star M)) ∈ (model M).incl ρ (star M) F ∧
        HEq x (Args.map (model M).inner ρ k x0) := by
  obtain rfl : V = star M := Subsingleton.elim _ _
  by_cases hk : arrow k = 1
  · have e : k = 𝟙 (star M) := by rw [SingleObj.id_as_one]; exact hk
    subst e
    exact ⟨x, hx, heq_of_eq (Args.map_id _ ρ _ x).symm⟩
  · obtain ⟨N, hN, hpin⟩ := hD (arrow k) hk
    obtain ⟨Z, hZ⟩ := Premodel.ideal_pinned_inner (natAction M) ρ (star M) (hullN N F)
      ⟨N, hN, hullN_pinned N F⟩
    have hZ' : (model M).incl ρ (star M) Z = hullN N F := hZ
    have hxZ := hWI Z (fun x0 h0 U k1 => by
      obtain rfl : U = star M := Subsingleton.elim _ _
      rw [hZ']
      exact ⟨arrow k1, fun _ _ => rfl, x0, h0, rfl⟩) k x hx
    rw [hZ'] at hxZ
    obtain ⟨k', hk', x0, h0, e⟩ := hxZ
    have hkk : k' = arrow k := tup_injective
      ((mem_iff_of_pinned hpin hk').2 (Set.mem_singleton _))
    rw [tupR_inj] at e
    refine ⟨x0, h0, heq_of_eq ?_⟩
    rw [← e.1, hkk]

/-- **Tame Rigidity at `ρ`** where the arrows other than the identity are finitely determined:
a weakly rigid relation is the transport of its extension (`weaklyRigid_transport`), and such a
relation, with all its transports, is weakly rigid, one object carrying every arrow. -/
theorem holds_tameRigidity_of (hD : ArrowsFinitelyDetermined M) (ρ : RTy) :
    (model M).Holds (𝟙 (star M)) (P.TameRigidity.quoted ρ) .nil := by
  have isModel : (model M).IsModel := MonoidModel.model_isModel M
  simp only [P.TameRigidity.quoted,
    (model M).holds_forall isModel, (model M).holds_imp isModel, (model M).holds_conj isModel,
    (model M).holds_box isModel, Premodel.holds_inclR isModel, Premodel.sem_boxR isModel,
    Premodel.sem_var, IEnv.get, IEnv.get_map, (model M).incl_map, Intension.mem_map,
    Set.mem_ofPred_eq, Category.comp_id, Category.id_comp]
  intro F ⟨hWP, hWI⟩
  refine ⟨fun {V} k x hx U k1 => ?_, fun {V} k Z hZ V1 k1 x hx => ?_⟩
  · obtain rfl : V = star M := Subsingleton.elim _ _
    obtain ⟨x0, h0, e⟩ := weaklyRigid_transport hD F hWI k x hx
    rw [eq_of_heq e, ← Args.map_comp]
    exact hWP x0 h0 U (k ≫ k1)
  · obtain rfl : V = star M := Subsingleton.elim _ _
    obtain rfl : V1 = star M := Subsingleton.elim _ _
    obtain ⟨x0, h0, e⟩ := weaklyRigid_transport hD F hWI (k ≫ k1) x hx
    rw [eq_of_heq e, Args.map_comp]
    exact hZ _ (hWP x0 h0 (star M) k) (star M) k1

/-! ### `evens-avoidable`, and Weakly Inextensible Comprehension -/

variable (M) in
/-- `evens-avoidable`: for every finite `N₀` there are an arrow `i` fixing `N₀` pointwise, an even
`b`, and a finite `N'` such that no arrow agreeing with `i` on `N'` sends an even number to `b`. -/
def EvensAvoidable : Prop :=
  ∀ N₀ : Set ℕ, N₀.Finite → ∃ i : M, (∀ x ∈ N₀, i • x = x) ∧ ∃ b : ℕ, Even b ∧
    ∃ N' : Set ℕ, N'.Finite ∧ ∀ g : M, (∀ x ∈ N', g • x = i • x) → ∀ c : ℕ, Even c → g • c ≠ b

/-- The property of being even, constantly: pinned down by `∅`. -/
abbrev evens : Intension (model M).inner (.arr .e .t) (star M) := {t | @Even ℕ _ t.2.1.1}

/-- **Weakly Inextensible Comprehension fails at `e → t`** where `evens-avoidable` holds, for the
property of being even: a coextensive `Y`, pinned down by a finite `N₀`, holds of `b` at the
arrow `i` fixing `N₀`, but the least property pinned down by `N'` including the evens
(`leastAbove`), which necessarily holds of what `Y` actually holds of, does not. -/
theorem not_wic_of_evensAvoidable (hE : EvensAvoidable M) :
    ¬ (model M).Holds (𝟙 (star M)) (P.WeaklyInextensibleComprehension.quoted (.arr .e .t)) .nil := by
  have isModel : (model M).IsModel := MonoidModel.model_isModel M
  simp only [P.WeaklyInextensibleComprehension.quoted,
    (model M).holds_forall isModel, (model M).holds_imp isModel, (model M).holds_conj isModel,
    (model M).holds_exists isModel, Premodel.holds_coextR isModel,
    (model M).holds_box isModel, Premodel.holds_inclR isModel, Premodel.sem_boxR isModel,
    Premodel.sem_var, IEnv.get, IEnv.get_map, (model M).incl_map, Intension.mem_map,
    Set.mem_ofPred_eq, Category.comp_id, Category.id_comp]
  intro H
  obtain ⟨X, hX⟩ := Premodel.ideal_pinned_inner (natAction M) (.arr .e .t) (star M) evens
    ⟨∅, Set.finite_empty, fun _ _ _ _ => rfl⟩
  have hX' : (model M).incl _ (star M) X = evens := hX
  obtain ⟨Y, hWI, hco⟩ := H X
  obtain ⟨N₀, hN₀, hYpin⟩ := Premodel.ideal_inner_finPinned (natAction M) (.rel (.arr .e .t)) (star M) Y
  obtain ⟨i, hi, b, hb, N', hN', hav⟩ := hE N₀ hN₀
  obtain ⟨Z, hZ⟩ := Premodel.ideal_pinned_inner (natAction M) (.arr .e .t) (star M)
    (leastAbove M {c | Even c} N') ⟨N', hN', leastAbove_pinned M _ N'⟩
  have hZ' : (model M).incl _ (star M) Z = leastAbove M {c | Even c} N' := hZ
  have hY1 : (⟨star M, ((b, PUnit.unit), (1 : M))⟩ : Tuple (model M).inner (.arr .e .t) (star M)) ∈
      (model M).incl _ (star M) Y :=
    (hco (b, PUnit.unit)).1 (by rw [hX']; exact hb)
  have hYi : (⟨star M, ((b, PUnit.unit), (i : star M ⟶ star M))⟩ :
      Tuple (model M).inner (.arr .e .t) (star M)) ∈ (model M).incl _ (star M) Y :=
    (mem_iff_of_pinnedR M hYpin (g := 1) (g' := i)
      (fun x hx => by rw [one_smul, hi x hx]) _).1 hY1
  have hiZ := hWI Z (fun x hx U k => by
    obtain rfl : U = star M := Subsingleton.elim _ _
    have hx' : @Even ℕ _ x.1 := by
      have := (hco x).2 hx
      rw [hX'] at this
      exact this
    rw [hZ']
    exact ⟨arrow k, fun _ _ => rfl, x.1, hx', rfl⟩) (i : star M ⟶ star M) (b, PUnit.unit) hYi
  rw [hZ'] at hiZ
  obtain ⟨g', hg', c, hc, e⟩ := hiZ
  exact hav g' hg' c hc e.symm

/-! ### The Axiom of Infinity at `e` -/

variable (M) in
/-- **The Axiom of Infinity at `e`**: the individuals are `ℕ`, and the model is extensionally
full, so the finite cardinalities' property is in the domain (`holds_axInf_of_infinite`). -/
theorem holds_axInf_e : (model M).Holds (𝟙 _) (axInf .e) .nil := by
  have : Infinite ((model M).Dom (model M).W₀ .e) := inferInstanceAs (Infinite ℕ)
  exact Premodel.holds_axInf_of_infinite (MonoidModel.model_isModel M) (Premodel.ideal_extFull _ _ _ _) (𝟙 _) .e

end Classicism.Meta.Intensional.MonoidModel
