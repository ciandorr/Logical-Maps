import Classicism.Models.FrameConditions
import Classicism.Models.FullActionModels
import Classicism.Models.GluedFreeMonoid
import Classicism.Models.Monoids
import Classicism.Models.PairInjCollapse
import Classicism.Models.SymmetricIdealMeets
import Classicism.Models.SymmetricCollapsePoint
import Classicism.Models.SymmetricFull
import Mathlib.Logic.Equiv.Fintype

/-!
# Models meeting the frame conditions

Proofs that the map's Lean models meet the conditions of `Models/FrameConditions.lean`, named in
their records' `lean.meets`. Each is about the model's category alone (and, for the conditions
on propositions, its domains): the full action models of §3 here.

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory

/-- A frame is comparable when every world sees every world other than the evaluation point,
which sees them all. -/
theorem comparableAt_of_sees_ne {C : Type} [SmallCategory C] {W : C}
    (h : ∀ s t : FrameWorld W, t ≠ FrameWorld.here W → s.Sees t) : ComparableAt W := by
  intro s t
  by_cases ht : t = FrameWorld.here W
  · exact Or.inr (ht ▸ FrameWorld.here_sees s)
  · exact Or.inl (h s t ht)

namespace FullActionModels

/-! ### The chain `W₀ → W₁` (`full-two-object-chain`) -/

theorem chain_directed : chain.DirectedArrows := directedAt_of_top (W := (0 : Fin 2)) 1 Fin.le_last

theorem chain_directed_everywhere : chain.DirectedArrowsEverywhere :=
  fun _ => directedAt_of_top 1 Fin.le_last

theorem chain_comparable : chain.ComparableArrows := comparableAt_of_linear (0 : Fin 2)

theorem chain_comparable_everywhere : chain.ComparableArrowsEverywhere :=
  fun _ => comparableAt_of_linear _

theorem chain_dead_end : chain.DeadEndArrow := deadEndAt_of_top (W := (0 : Fin 2)) 1 Fin.le_last

theorem chain_dead_end_everywhere : chain.DeadEndArrowsEverywhere :=
  fun _ => deadEndAt_of_top 1 Fin.le_last

/-! ### The retract (`full-two-object-retract`) -/

/-- An arrow into `W₁` is the identity of `W₁` or the constant `false`. -/
theorem retract_into_W₁ {V : retractCat.Ob} (t : V ⟶ W₁) :
    (∃ e : V = W₁, e ▸ t = 𝟙 W₁) ∨ FunCat.fn t = fun _ => false := by
  obtain ⟨f, hf⟩ := t
  cases V with
  | true =>
    rcases hf with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr rfl
  | false => exact Or.inr (funext fun _ => hf)

/-- The constant arrow `false` into `W₁`. -/
def toFalse (V : retractCat.Ob) : V ⟶ W₁ :=
  FunCat.arr (F := retractCat) (i := V) (j := W₁) (fun _ => false) (by cases V <;> first | rfl | exact Or.inr rfl)

/-- The arrow into `W₀`. -/
def toW₀ (V : retractCat.Ob) : V ⟶ W₀ :=
  FunCat.arr (F := retractCat) (i := V) (j := W₀) (fun _ => ()) (by cases V <;> trivial)

/-- Out of every object, every world sees every world other than the evaluation point. -/
theorem retract_sees {V : retractCat.Ob} (s t : FrameWorld V) (ht : t ≠ FrameWorld.here V) :
    s.Sees t := by
  obtain ⟨T, t⟩ := t
  cases T with
  | false => exact ⟨toW₀ _, FunCat.hom_ext (funext fun _ => rfl)⟩
  | true =>
    rcases retract_into_W₁ t with ⟨rfl, e⟩ | e
    · exact absurd (by simp only at e; rw [e]) ht
    · exact ⟨toFalse _, FunCat.hom_ext (by rw [e]; rfl)⟩

theorem retract_comparable_everywhere : retract.ComparableArrowsEverywhere :=
  fun _ => comparableAt_of_sees_ne retract_sees

theorem retract_comparable : retract.ComparableArrows := retract_comparable_everywhere (𝟙 _)

theorem retract_directed_everywhere : retract.DirectedArrowsEverywhere :=
  fun {V} _ => directedAt_of_sink ⟨W₀, toW₀ V⟩ fun _ =>
    ⟨toW₀ _, FunCat.hom_ext (funext fun _ => rfl)⟩

theorem retract_directed : retract.DirectedArrows := retract_directed_everywhere (𝟙 _)

/-! ### The retract with two retractions (`full-two-object-double-retraction`) -/

/-- Every world after `W₀` sees `W₀`: `j_0 ∘ h = 1`. -/
theorem doubleRetraction_directed : doubleRetraction.DirectedArrows := by
  refine directedAt_of_sink (W := DRObj.w0) (FrameWorld.here _) fun ⟨U, u⟩ => ?_
  cases U with
  | w0 => exact ⟨(() : DRHom .w0 .w0), rfl⟩
  | w1 => exact ⟨drj false, rfl⟩

/-- At `W₁`, the worlds after `j_0` and after `j_1` are apart. -/
theorem doubleRetraction_undirected_somewhere : doubleRetraction.UndirectedArrowsSomewhere := by
  refine ⟨DRObj.w1, drh, ⟨DRObj.w0, drj false⟩, ⟨DRObj.w0, drj true⟩, ?_⟩
  rintro ⟨U, u⟩ ⟨m, hm⟩ ⟨m', hm'⟩
  cases U with
  | w0 =>
    change (false : Bool) = u at hm
    change (true : Bool) = u at hm'
    exact Bool.false_ne_true (hm.trans hm'.symm)
  | w1 =>
    change (some false : Option Bool) = u at hm
    change (some true : Option Bool) = u at hm'
    exact Bool.false_ne_true (Option.some.inj (hm.trans hm'.symm))

/-! ### The surjections of `ℕ` (`full-surjection-monoid`) -/

/-- `n ↦ ⌊(n + 1) / 2⌋`, which identifies `2n + 1` and `2n + 2`. -/
def half' : surj := ⟨fun n => (n + 1) / 2, fun y => ⟨2 * y, by show (2 * y + 1) / 2 = y; omega⟩⟩

/-- No surjection is constant on the classes of both kernels: a common later world of halving and
`half'` would be constant. -/
theorem surj_undirected : (MSet.model surj).UndirectedArrows := by
  refine ⟨monoidWorld half, monoidWorld half', ?_⟩
  intro u hu hu'
  obtain ⟨b, rfl⟩ := eq_monoidWorld u
  obtain ⟨m, rfl⟩ := (monoidWorld_sees_iff _ _).1 hu
  obtain ⟨m', hm'⟩ := (monoidWorld_sees_iff _ _).1 hu'
  let F : ℕ → ℕ := fun n => ((m * half : surj) : Function.End ℕ) n
  have hF : ∀ n, F n = (m : Function.End ℕ) (n / 2) := fun _ => rfl
  have hF' : ∀ n, F n = (m' : Function.End ℕ) ((n + 1) / 2) := fun n =>
    (congrFun (congrArg Subtype.val hm') n).symm
  have hconst : ∀ n, F n = F 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hF (j + j + 1), hF (j + j), show (j + j + 1) / 2 = (j + j) / 2 by omega]
      · rw [hF' (2 * j + 1 + 1), hF' (2 * j + 1),
          show (2 * j + 1 + 1 + 1) / 2 = (2 * j + 1 + 1) / 2 by omega]
  obtain ⟨n, hn⟩ := (m * half : surj).2 (F 0 + 1)
  have : F n = F 0 + 1 := hn
  have := hconst n
  omega

end FullActionModels

/-! ### The idempotent monoid (`full-idempotent-monoid`) -/

namespace Idem

theorem k_mul (m : Idem) : k * m = k := by cases m <;> rfl

/-- Every world sees `k`. -/
theorem sees_k (s : FrameWorld (SingleObj.star Idem)) : s.Sees (monoidWorld k) := by
  obtain ⟨a, rfl⟩ := eq_monoidWorld s
  exact (monoidWorld_sees_iff _ _).2 ⟨k, k_mul a⟩

theorem directed : (MSet.model Idem).DirectedArrows := directedAt_of_sink _ sees_k

theorem directed_everywhere : (MSet.model Idem).DirectedArrowsEverywhere :=
  SingleObj.everywhere (P := DirectedAt) directed

/-- `k` sees only itself. -/
theorem dead_end : (MSet.model Idem).DeadEndArrow := by
  refine deadEndAt_of (W := SingleObj.star Idem) (monoidWorld k) fun t ht => ?_
  obtain ⟨b, rfl⟩ := eq_monoidWorld t
  obtain ⟨m, hm⟩ := (monoidWorld_sees_iff _ _).1 ht
  rw [← hm, mul_k]

theorem dead_end_everywhere : (MSet.model Idem).DeadEndArrowsEverywhere :=
  SingleObj.everywhere (P := DeadEndAt) dead_end

/-- The arrows are `1` and `k = k ∘ 1`. -/
theorem comparable : (MSet.model Idem).ComparableArrows := by
  intro s t
  obtain ⟨a, rfl⟩ := eq_monoidWorld s
  obtain ⟨b, rfl⟩ := eq_monoidWorld t
  cases a with
  | one => exact Or.inl ((monoidWorld_sees_iff _ _).2 ⟨b, mul_one b⟩)
  | k =>
    cases b with
    | one => exact Or.inr ((monoidWorld_sees_iff _ _).2 ⟨k, mul_one k⟩)
    | k => exact Or.inl (FrameWorld.Sees.refl _)

theorem comparable_everywhere : (MSet.model Idem).ComparableArrowsEverywhere :=
  SingleObj.everywhere (P := ComparableAt) comparable

end Idem

/-! ### The free monoid (`full-free-monoid-glued-constants` and `-singleton`)

The worlds are the words; a word sees its extensions. Two distinct generators give two words
with no common extension, and the words of even length are lost and regained after each word. -/

namespace FreeObj

variable {G : Type}

theorem frameWorld_eq (s : FrameWorld (FreeObj.star : FreeObj G)) :
    ∃ w : List G, s = ⟨FreeObj.star, w⟩ := by
  obtain ⟨⟨⟩, w⟩ := s
  exact ⟨w, rfl⟩

/-- The words of two distinct generators have no common extension. -/
theorem undirectedAt {a b : G} (hab : a ≠ b) : UndirectedAt (FreeObj.star : FreeObj G) := by
  refine ⟨⟨_, gen a⟩, ⟨_, gen b⟩, ?_⟩
  rintro ⟨U, u⟩ ⟨m, hm⟩ ⟨m', hm'⟩
  have e : a :: (m : List G) = b :: (m' : List G) := hm.trans hm'.symm
  exact hab (List.cons.inj e).1

/-- The words of even length, a proposition in a full model. -/
theorem exists_even {Sig : Signature} {B : Premodel Sig (FreeObj G)} (hF : B.Full) :
    ∃ x : B.Dom FreeObj.star (.rel .t),
      ∀ s : FrameWorld (FreeObj.star : FreeObj G), B.Mem x s ↔ Even (word s.2).length :=
  hF.exists_mem _ {s | Even (word s.2).length}

/-- In a full model on the free monoid with a generator, the words of even length are split. -/
theorem splitPropositionAt {Sig : Signature} {B : Premodel Sig (FreeObj G)} (hF : B.Full) (a : G) :
    B.SplitPropositionAt FreeObj.star := by
  obtain ⟨x, hx⟩ := exists_even (B := B) hF
  refine ⟨x, fun s => ?_⟩
  obtain ⟨w, rfl⟩ := frameWorld_eq s
  have hs : FrameWorld.Sees (⟨FreeObj.star, w⟩ : FrameWorld (FreeObj.star : FreeObj G))
      ⟨FreeObj.star, w ++ [a]⟩ := ⟨gen a, rfl⟩
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  by_cases he : Even w.length
  · refine ⟨⟨_, FrameWorld.Sees.refl _, (hx _).2 he⟩, ⟨_, hs, fun h => ?_⟩⟩
    have := (hx _).1 h
    simp only [word, hlen, Nat.even_add_one] at this
    exact this he
  · refine ⟨⟨_, hs, (hx _).2 ?_⟩, ⟨_, FrameWorld.Sees.refl _, fun h => he ((hx _).1 h)⟩⟩
    simp only [word, hlen, Nat.even_add_one]
    exact he

/-- In a full model on the free monoid with a generator, the words of even length recur. -/
theorem recurrentPropositionAt {Sig : Signature} {B : Premodel Sig (FreeObj G)} (hF : B.Full)
    (a : G) : B.RecurrentPropositionAt FreeObj.star := by
  obtain ⟨x, hx⟩ := exists_even (B := B) hF
  refine ⟨x, (hx _).2 ⟨0, rfl⟩, fun s hs => ?_⟩
  obtain ⟨w, rfl⟩ := frameWorld_eq s
  have he : Even w.length := (hx _).1 hs
  refine ⟨⟨FreeObj.star, w ++ [a]⟩, ⟨gen a, rfl⟩, fun h => ?_,
    ⟨FreeObj.star, w ++ [a] ++ [a]⟩, ⟨gen a, rfl⟩, (hx _).2 ?_⟩
  · have := (hx _).1 h
    simp only [word, List.length_append, List.length_singleton, Nat.even_add_one] at this
    exact this he
  · simp only [word, List.length_append, List.length_singleton]
    rw [add_assoc]
    exact he.add (by decide)

/-- Two distinct sentences of `Σ`, generators of the free monoid of the glued members. -/
theorem sentSig_top_ne_bot : (Term.top : SentSig) ≠ Term.bot := by
  intro h
  cases h

end FreeObj

namespace FreeMonoidMembers

theorem thread_undirected : freeMonoidThread.model.UndirectedArrows :=
  FreeObj.undirectedAt FreeObj.sentSig_top_ne_bot
theorem singleton_undirected : freeMonoidSingleton.model.UndirectedArrows :=
  FreeObj.undirectedAt FreeObj.sentSig_top_ne_bot

theorem thread_undirected_somewhere : freeMonoidThread.model.UndirectedArrowsSomewhere :=
  ⟨_, 𝟙 _, thread_undirected⟩
theorem singleton_undirected_somewhere : freeMonoidSingleton.model.UndirectedArrowsSomewhere :=
  ⟨_, 𝟙 _, singleton_undirected⟩

theorem thread_incomparable : freeMonoidThread.model.IncomparableArrows :=
  thread_undirected.incomparableAt
theorem singleton_incomparable : freeMonoidSingleton.model.IncomparableArrows :=
  singleton_undirected.incomparableAt

theorem thread_incomparable_somewhere : freeMonoidThread.model.IncomparableArrowsSomewhere :=
  ⟨_, 𝟙 _, thread_incomparable⟩
theorem singleton_incomparable_somewhere : freeMonoidSingleton.model.IncomparableArrowsSomewhere :=
  ⟨_, 𝟙 _, singleton_incomparable⟩

theorem thread_split : freeMonoidThread.model.SplitProposition :=
  FreeObj.splitPropositionAt (GluedData.full _) Term.top
theorem singleton_split : freeMonoidSingleton.model.SplitProposition :=
  FreeObj.splitPropositionAt (GluedData.full _) Term.top

theorem thread_split_somewhere : freeMonoidThread.model.SplitPropositionSomewhere :=
  ⟨_, 𝟙 _, thread_split⟩
theorem singleton_split_somewhere : freeMonoidSingleton.model.SplitPropositionSomewhere :=
  ⟨_, 𝟙 _, singleton_split⟩

theorem thread_recurrent : freeMonoidThread.model.RecurrentProposition :=
  FreeObj.recurrentPropositionAt (GluedData.full _) Term.top
theorem singleton_recurrent : freeMonoidSingleton.model.RecurrentProposition :=
  FreeObj.recurrentPropositionAt (GluedData.full _) Term.top

end FreeMonoidMembers

/-! ### The finite-support models on one object (`finite-support-one-object`)

The frame of `MonoidModel.model M` is the monoid `M`: an arrow `a` sees `m * a`. -/

/-- A left zero, `z * a = z` for every `a`, is seen from every world. -/
theorem directedAt_of_leftZero {M : Type} [Monoid M] (z : M) (hz : ∀ a : M, z * a = z) :
    DirectedAt (SingleObj.star M) :=
  directedAt_of_sink (monoidWorld z) fun s => by
    obtain ⟨a, rfl⟩ := eq_monoidWorld s
    exact (monoidWorld_sees_iff _ _).2 ⟨z, hz a⟩

/-- A monoid in which of any two elements one is a left multiple of the other is comparable. -/
theorem comparableAt_of_divides {M : Type} [Monoid M]
    (h : ∀ a b : M, (∃ m, m * a = b) ∨ ∃ m, m * b = a) : ComparableAt (SingleObj.star M) := by
  intro s t
  obtain ⟨a, rfl⟩ := eq_monoidWorld s
  obtain ⟨b, rfl⟩ := eq_monoidWorld t
  exact h a b

namespace Monoids

open MonoidModel

/-- The constant map `0`, in a monoid of maps of `ℕ` containing it, is seen from every world. -/
theorem directed_of_const {S : Submonoid F} (h0 : (fun _ => 0 : F) ∈ S) :
    (model S).DirectedArrows :=
  directedAt_of_leftZero (⟨fun _ => 0, h0⟩ : S) fun _ => Subtype.ext rfl

/-- `finite-support-identity-or-collapse`: the constant map `c₀` collapses `0` and `1`. -/
theorem mono01_directed : (model mono01).DirectedArrows := directed_of_const (Mono01.zero).2

/-- `finite-support-monotone-maps`: the constant map `c₀` is monotone. -/
theorem mono_directed : (model mono).DirectedArrows := directed_of_const (Mono.zero).2

/-- `finite-support-pair-injections-or-collapses`: the constant map `c₀` is a collapse. -/
theorem pairInjCol_directed : (model pairInjCol).DirectedArrows :=
  directed_of_const (S := pairInjCol) (Or.inr rfl)

/-- `finite-support-truncations`: `g_n ∘ g_m = g_{min n m}`, and the identity comes first. -/
theorem truncs_comparable : (model truncs).ComparableArrows := by
  refine comparableAt_of_divides fun a b => ?_
  obtain ⟨f, rfl | ⟨n, rfl⟩⟩ := a
  · exact Or.inl ⟨b, mul_one b⟩
  obtain ⟨f', rfl | ⟨n', rfl⟩⟩ := b
  · exact Or.inr ⟨⟨trunc n, Or.inr ⟨n, rfl⟩⟩, mul_one _⟩
  rcases le_total n n' with h | h
  · refine Or.inr ⟨⟨trunc n, Or.inr ⟨n, rfl⟩⟩, Subtype.ext (funext fun m => ?_)⟩
    show min (min m n') n = min m n
    omega
  · refine Or.inl ⟨⟨trunc n', Or.inr ⟨n', rfl⟩⟩, Subtype.ext (funext fun m => ?_)⟩
    show min (min m n) n' = min m n'
    omega

theorem truncs_comparable_everywhere : (model truncs).ComparableArrowsEverywhere :=
  SingleObj.everywhere (P := ComparableAt) truncs_comparable

/-- `finite-support-truncated-shifts`: `k_n = k_{n-m} ∘ k_m` for `m ≤ n`. -/
theorem shifts_comparable : (model shifts).ComparableArrows := by
  refine comparableAt_of_divides fun a b => ?_
  obtain ⟨f, ⟨n, rfl⟩⟩ := a
  obtain ⟨f', ⟨n', rfl⟩⟩ := b
  rcases le_total n n' with h | h
  · refine Or.inl ⟨⟨shift (n' - n), ⟨n' - n, rfl⟩⟩, Subtype.ext (funext fun m => ?_)⟩
    show m - n - (n' - n) = m - n'
    omega
  · refine Or.inr ⟨⟨shift (n - n'), ⟨n - n', rfl⟩⟩, Subtype.ext (funext fun m => ?_)⟩
    show m - n' - (n - n') = m - n
    omega

theorem shifts_comparable_everywhere : (model shifts).ComparableArrowsEverywhere :=
  SingleObj.everywhere (P := ComparableAt) shifts_comparable

/-- `finite-support-dyadic-roundings`: `f_n ∘ f_k = f_{max n k}`. -/
theorem pow2_comparable : (model pow2).ComparableArrows := by
  refine comparableAt_of_divides fun a b => ?_
  obtain ⟨f, ⟨n, rfl⟩⟩ := a
  obtain ⟨f', ⟨n', rfl⟩⟩ := b
  rcases le_total n n' with h | h
  · refine Or.inl ⟨⟨round n', ⟨n', rfl⟩⟩, Subtype.ext ?_⟩
    show round n' ∘ round n = round n'
    rw [round_comp, max_eq_left h]
  · refine Or.inr ⟨⟨round n, ⟨n, rfl⟩⟩, Subtype.ext ?_⟩
    show round n ∘ round n' = round n
    rw [round_comp, max_eq_left h]

theorem pow2_comparable_everywhere : (model pow2).ComparableArrowsEverywhere :=
  SingleObj.everywhere (P := ComparableAt) pow2_comparable

/-! #### Propositions of the finite-support models -/

/-- A predicate on the arrows depending only on their values on a finite set is a proposition. -/
theorem exists_mem_of_pinned {M : Type} [Monoid M] [MulAction M ℕ] (P : M → Prop) (N : Set ℕ)
    (hN : N.Finite) (h : ∀ g g' : M, (∀ x ∈ N, g • x = g' • x) → (P g ↔ P g')) :
    ∃ x : (model M).Dom (SingleObj.star M) (.rel .t),
      ∀ g : M, (model M).Mem x (monoidWorld g) ↔ P g := by
  obtain ⟨q, hq⟩ := exists_inner ⟨N, hN, ofPred_pinned P N h⟩
  refine ⟨q, fun g => ?_⟩
  change tup g ∈ (model M).Incl _ (SingleObj.star M) q ↔ _
  rw [hq]
  exact mem_ofPred

/-- **Split by a point**, in a finite-support model: after every arrow `g` come an arrow sending
`a` into `E` and one sending it outside. -/
theorem splitByAPoint_of {M : Type} [Monoid M] [MulAction M ℕ] (a : ℕ) (E : Set ℕ)
    (h : ∀ g : M, (∃ m : M, (m * g) • a ∈ E) ∧ ∃ m : M, (m * g) • a ∉ E) :
    (model M).SplitByAPoint := by
  obtain ⟨x, hx⟩ := exists_mem_of_pinned (M := M) (fun g => g • a ∈ E) {a} (Set.finite_singleton a)
    fun g g' hg => by rw [hg a rfl]
  refine ⟨x, a, fun _ => E, fun s => ?_, fun s => ?_⟩
  · obtain ⟨g, rfl⟩ := eq_monoidWorld s
    exact hx g
  · obtain ⟨g, rfl⟩ := eq_monoidWorld s
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := h g
    exact ⟨⟨_, (monoidWorld_sees_iff g (m * g)).2 ⟨m, rfl⟩, (hx _).2 hm⟩,
      ⟨_, (monoidWorld_sees_iff g (m' * g)).2 ⟨m', rfl⟩, fun h => hm' ((hx _).1 h)⟩⟩

/-- The arrows identifying `i` and `j`: a persistent proposition, since a later arrow keeps
identified points identified. -/
theorem exists_identifying {M : Type} [Monoid M] [MulAction M ℕ] (i j : ℕ) :
    ∃ x : (model M).Dom (SingleObj.star M) (.rel .t),
      (∀ g : M, (model M).Mem x (monoidWorld g) ↔ g • i = g • j) ∧ (model M).PersistentProp x := by
  obtain ⟨x, hx⟩ := exists_mem_of_pinned (M := M) (fun g => g • i = g • j) {i, j}
    ((Set.finite_singleton j).insert i) fun g g' hg => by
      rw [hg i (Set.mem_insert _ _), hg j (Set.mem_insert_of_mem _ rfl)]
  refine ⟨x, hx, fun s t hst hs => ?_⟩
  obtain ⟨g, rfl⟩ := eq_monoidWorld s
  obtain ⟨g', rfl⟩ := eq_monoidWorld t
  obtain ⟨m, rfl⟩ := (monoidWorld_sees_iff _ _).1 hst
  rw [hx] at hs ⊢
  rw [mul_smul, mul_smul, hs]

/-- **Crossing persistent propositions**, in a finite-support model: the arrows identifying `1`
and `2`, and those identifying `2` and `3`, given an arrow in each but not the other. -/
theorem crossingPersistent_of {M : Type} [Monoid M] [MulAction M ℕ] (k k' : M)
    (hk : k • 1 = k • 2 ∧ k • 2 ≠ k • 3) (hk' : k' • 2 = k' • 3 ∧ k' • 1 ≠ k' • 2) :
    (model M).CrossingPersistentPropositions := by
  obtain ⟨x, hx, px⟩ := exists_identifying (M := M) 1 2
  obtain ⟨y, hy, py⟩ := exists_identifying (M := M) 2 3
  exact ⟨x, y, px, py, ⟨monoidWorld k, (hx k).2 hk.1, fun h => hk.2 ((hy k).1 h)⟩,
    ⟨monoidWorld k', (hy k').2 hk'.1, fun h => hk'.2 ((hx k').1 h)⟩⟩

/-- The monotone surjection merging `{0, 1, 2}`. -/
def merge3 : F := fun n => n - 2

/-- The monotone surjection merging `{0, 1}` and `{2, 3}`. -/
def merge22 : F := fun n => if n ≤ 1 then 0 else if n ≤ 3 then 1 else n - 2

theorem merge3_mono : Monotone merge3 := fun _ _ h => Nat.sub_le_sub_right h 2

theorem merge3_surj : Function.Surjective merge3 := fun y => ⟨y + 2, by show y + 2 - 2 = y; omega⟩

theorem merge22_mono : Monotone merge22 := fun a b h => by
  simp only [merge22]
  split_ifs <;> omega

theorem merge22_surj : Function.Surjective merge22 := fun y => by
  rcases y with _ | _ | y
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨y + 4, by simp only [merge22]; split_ifs <;> omega⟩

theorem merge3_spec {S : Submonoid F} (h : merge3 ∈ S) :
    (⟨merge3, h⟩ : S) • 1 = (⟨merge3, h⟩ : S) • 2 ∧ (⟨merge3, h⟩ : S) • 2 ≠ (⟨merge3, h⟩ : S) • 3 :=
  ⟨rfl, by show ¬ (merge3 2 = merge3 3); decide⟩

theorem merge22_spec {S : Submonoid F} (h : merge22 ∈ S) :
    (⟨merge22, h⟩ : S) • 2 = (⟨merge22, h⟩ : S) • 3 ∧ (⟨merge22, h⟩ : S) • 1 ≠ (⟨merge22, h⟩ : S) • 2 :=
  ⟨rfl, by show ¬ (merge22 1 = merge22 2); decide⟩

theorem crossing_of_merges {S : Submonoid F} (h3 : merge3 ∈ S) (h22 : merge22 ∈ S) :
    (model S).CrossingPersistentPropositions :=
  crossingPersistent_of _ _ (merge3_spec h3) (merge22_spec h22)

theorem mono01_crossing : (model mono01).CrossingPersistentPropositions :=
  crossing_of_merges ⟨merge3_mono, Or.inl rfl⟩ ⟨merge22_mono, Or.inl rfl⟩

theorem mono_crossing : (model mono).CrossingPersistentPropositions :=
  crossing_of_merges merge3_mono merge22_mono

theorem monoSurj_crossing : (model monoSurj).CrossingPersistentPropositions :=
  crossing_of_merges ⟨merge3_mono, merge3_surj⟩ ⟨merge22_mono, merge22_surj⟩

theorem monoSurj01_crossing : (model monoSurj01).CrossingPersistentPropositions :=
  crossing_of_merges ⟨merge3_mono, merge3_surj, Or.inl rfl⟩ ⟨merge22_mono, merge22_surj, Or.inl rfl⟩

theorem pairInjCol_crossing : (model pairInjCol).CrossingPersistentPropositions :=
  crossing_of_merges (S := pairInjCol) (Or.inr rfl) (Or.inr rfl)

/-- The constant maps `c₀` and `c₁`, in a monoid of maps of `ℕ` containing them, split the
arrows by where they send `0`. -/
theorem splitByAPoint_of_consts {S : Submonoid F} (h0 : (fun _ => 0 : F) ∈ S)
    (h1 : (fun _ => 1 : F) ∈ S) : (model S).SplitByAPoint :=
  splitByAPoint_of 0 {0} fun _ => ⟨⟨⟨_, h0⟩, rfl⟩, ⟨⟨_, h1⟩, by show ¬ ((1 : ℕ) = 0); decide⟩⟩

theorem mono01_split : (model mono01).SplitByAPoint :=
  splitByAPoint_of_consts ⟨monotone_const, Or.inl rfl⟩ ⟨monotone_const, Or.inl rfl⟩

theorem mono_split : (model mono).SplitByAPoint :=
  splitByAPoint_of_consts monotone_const monotone_const

theorem pairInjCol_split : (model pairInjCol).SplitByAPoint :=
  splitByAPoint_of_consts (S := pairInjCol) (Or.inr rfl) (Or.inr rfl)

/-- `finite-support-permutations`: after a permutation `g` come one fixing `0`, through the
transposition of `g 0` and `0`, and one moving it, through that of `g 0` and `1`. -/
theorem perm_split : (model (Equiv.Perm ℕ)).SplitByAPoint :=
  splitByAPoint_of 0 {0} fun g => ⟨⟨Equiv.swap (g 0) 0, by
      show Equiv.swap (g 0) 0 (g 0) = 0
      exact Equiv.swap_apply_left (α := ℕ) _ _⟩,
    ⟨Equiv.swap (g 0) 1, by
      show Equiv.swap (g 0) 1 (g 0) ≠ 0
      rw [Equiv.swap_apply_left]
      decide⟩⟩

/-! #### Non-increasing arrows -/

/-- A finite-support model whose arrows lower every number has non-increasing arrows, numbering
the points by themselves; its propositions are pinned down by finite sets. -/
theorem nonIncreasing_of {M : Type} [Monoid M] [MulAction M ℕ] (h : ∀ (g : M) (y : ℕ), g • y ≤ y) :
    (model M).NonIncreasingArrows := by
  classical
  refine ⟨fun _ y => y, fun _ _ m y => h _ y, fun x => ?_⟩
  obtain ⟨N, hN, hp⟩ := finPinned'_Incl x
  refine ⟨hN.toFinset, fun s t hst => ?_⟩
  obtain ⟨g, rfl⟩ := eq_monoidWorld s
  obtain ⟨g', rfl⟩ := eq_monoidWorld t
  exact mem_iff_of_pinned hp fun n hn => hst n (hN.mem_toFinset.2 hn)

/-- A monotone surjection of `ℕ` lowers every number: it fixes `0` and climbs by at most one. -/
theorem le_self_of_mono_surj {f : ℕ → ℕ} (hm : Monotone f) (hs : Function.Surjective f) :
    ∀ y, f y ≤ y := by
  intro y
  induction y with
  | zero =>
    obtain ⟨x, hx⟩ := hs 0
    have := hm (Nat.zero_le x)
    omega
  | succ y ih =>
    have h1 : f (y + 1) ≤ f y + 1 := by
      by_contra H
      push Not at H
      obtain ⟨x, hx⟩ := hs (f y + 1)
      rcases le_or_gt x y with hxy | hxy
      · have := hm hxy
        omega
      · have := hm (show y + 1 ≤ x from hxy)
        omega
    omega

theorem truncs_nonIncreasing : (model truncs).NonIncreasingArrows :=
  nonIncreasing_of fun g y => by
    obtain ⟨f, rfl | ⟨n, rfl⟩⟩ := g
    · exact le_refl y
    · exact min_le_left y n

theorem shifts_nonIncreasing : (model shifts).NonIncreasingArrows :=
  nonIncreasing_of fun g y => by
    obtain ⟨f, ⟨n, rfl⟩⟩ := g
    exact Nat.sub_le y n

theorem pow2_nonIncreasing : (model pow2).NonIncreasingArrows :=
  nonIncreasing_of fun g y => by
    obtain ⟨f, ⟨j, rfl⟩⟩ := g
    exact Nat.mul_div_le y (2 ^ j)

theorem monoSurj_nonIncreasing : (model monoSurj).NonIncreasingArrows :=
  nonIncreasing_of fun g y => le_self_of_mono_surj g.2.1 g.2.2 y

theorem monoSurj01_nonIncreasing : (model monoSurj01).NonIncreasingArrows :=
  nonIncreasing_of fun g y => le_self_of_mono_surj g.2.1 g.2.2.1 y

/-- The propositions of a finite-support model are pinned down by finite sets, numbering the
points by themselves. -/
theorem pinnedByNumbers (M : Type) [Monoid M] [MulAction M ℕ] :
    (model M).PinnedByNumbers (SingleObj.star M) (fun _ y => y) := by
  classical
  intro x
  obtain ⟨N, hN, hp⟩ := finPinned'_Incl x
  refine ⟨hN.toFinset, fun s t hst => ?_⟩
  obtain ⟨g, rfl⟩ := eq_monoidWorld s
  obtain ⟨g', rfl⟩ := eq_monoidWorld t
  exact mem_iff_of_pinned hp fun n hn => hst n (hN.mem_toFinset.2 hn)

/-- A finite-support model whose arrows lower every number and which, for every bound `K`, has
an arrow sending every number up to `K` to `0`, is eventually fixed at `0` on every finite set. -/
theorem eventuallyFixed_of {M : Type} [Monoid M] [MulAction M ℕ]
    (hle : ∀ (g : M) (y : ℕ), g • y ≤ y) (hK : ∀ K : ℕ, ∃ m : M, ∀ y ≤ K, m • y = 0) :
    (model M).EventuallyFixedOnFiniteSets := by
  refine ⟨fun _ y => y, pinnedByNumbers M, fun N => ?_⟩
  change Finset ℕ at N
  refine ⟨fun _ => 0, fun s => ?_, fun s t hs hst => ?_⟩
  · obtain ⟨g, rfl⟩ := eq_monoidWorld s
    obtain ⟨K, hK'⟩ : ∃ K : ℕ, ∀ n ∈ N, n ≤ K :=
      ⟨N.sup id, fun n hn => Finset.le_sup (f := id) hn⟩
    obtain ⟨m, hm⟩ := hK K
    refine ⟨monoidWorld (m * g), (monoidWorld_sees_iff _ _).2 ⟨m, rfl⟩, fun n hn => ?_⟩
    show (m * g) • (@id ℕ n) = (0 : ℕ)
    rw [mul_smul]
    exact hm _ ((hle g n).trans (hK' n hn))
  · obtain ⟨g, rfl⟩ := eq_monoidWorld s
    obtain ⟨g', rfl⟩ := eq_monoidWorld t
    obtain ⟨m, rfl⟩ := (monoidWorld_sees_iff _ _).1 hst
    intro n hn
    show (m * g) • (@id ℕ n) = (0 : ℕ)
    rw [mul_smul, show g • (@id ℕ n) = (0 : ℕ) from hs n hn]
    exact Nat.le_zero.1 (hle m 0)

theorem truncs_eventuallyFixed : (model truncs).EventuallyFixedOnFiniteSets :=
  eventuallyFixed_of (fun g y => by
      obtain ⟨f, rfl | ⟨n, rfl⟩⟩ := g
      · exact le_refl y
      · exact min_le_left y n)
    fun _ => ⟨⟨trunc 0, Or.inr ⟨0, rfl⟩⟩, fun y _ => Nat.min_zero y⟩

theorem shifts_eventuallyFixed : (model shifts).EventuallyFixedOnFiniteSets :=
  eventuallyFixed_of (fun g y => by
      obtain ⟨f, ⟨n, rfl⟩⟩ := g
      exact Nat.sub_le y n)
    fun K => ⟨⟨shift K, ⟨K, rfl⟩⟩, fun y hy => Nat.sub_eq_zero_of_le hy⟩

theorem pow2_eventuallyFixed : (model pow2).EventuallyFixedOnFiniteSets :=
  eventuallyFixed_of (fun g y => by
      obtain ⟨f, ⟨j, rfl⟩⟩ := g
      exact Nat.mul_div_le y (2 ^ j))
    fun K => ⟨⟨round K, ⟨K, rfl⟩⟩, fun y hy => by
      show 2 ^ K * (y / 2 ^ K) = 0
      rw [Nat.div_eq_of_lt (lt_of_le_of_lt hy (Nat.lt_two_pow_self)), mul_zero]⟩

/-- `n ↦ n - (K + 1)`, a monotone surjection collapsing `0` and `1`. -/
def dropBy (K : ℕ) : F := fun n => n - (K + 1)

theorem dropBy_mono (K : ℕ) : Monotone (dropBy K) := fun _ _ h => Nat.sub_le_sub_right h _

theorem dropBy_surj (K : ℕ) : Function.Surjective (dropBy K) :=
  fun y => ⟨y + (K + 1), by simp [dropBy]⟩

theorem monoSurj_eventuallyFixed : (model monoSurj).EventuallyFixedOnFiniteSets :=
  eventuallyFixed_of (fun g y => le_self_of_mono_surj g.2.1 g.2.2 y)
    fun K => ⟨⟨dropBy K, dropBy_mono K, dropBy_surj K⟩, fun y hy => by
      show y - (K + 1) = 0
      omega⟩

theorem monoSurj01_eventuallyFixed : (model monoSurj01).EventuallyFixedOnFiniteSets :=
  eventuallyFixed_of (fun g y => le_self_of_mono_surj g.2.1 g.2.2.1 y)
    fun K => ⟨⟨dropBy K, dropBy_mono K, dropBy_surj K, Or.inl (by simp [dropBy])⟩, fun y hy => by
      show y - (K + 1) = 0
      omega⟩

end Monoids

/-! ### Categories of functions: constant arrows

In a category of functions, a constant arrow into a fixed object, present out of every object,
is seen from every world: `c ∘ h = c`. -/

theorem FunCat.directedAt_of_const {F : FunCat} {W : F.Ob} (T : F.Ob) (v : F.X T)
    (hc : ∀ U : F.Ob, F.Arr (fun _ : F.X U => v)) : DirectedAt W :=
  directedAt_of_sink ⟨T, FunCat.arr _ (hc W)⟩ fun ⟨U, _⟩ =>
    ⟨FunCat.arr _ (hc U), FunCat.hom_ext rfl⟩

namespace SymIdeal

/-- `symmetric-range-gap`: the constant map `1` omits `0` from its range. -/
theorem rangeGap_directed : (Base.toSym rangeGap).model.DirectedArrows :=
  FunCat.directedAt_of_const (F := rangeGap.cat) () (1 : ℕ) fun _ => Or.inr fun _ => one_ne_zero

/-- `symmetric-range-gap-without-actuality`: likewise. -/
theorem rangeGapNoAct_directed : (Base.toSym rangeGapNoAct).model.DirectedArrows :=
  FunCat.directedAt_of_const (F := rangeGapNoAct.cat) () (1 : ℕ) fun _ => Or.inr fun _ => one_ne_zero

/-- `symmetric-two-object-unpinned`: every arrow leads to a constant map into the second
object. -/
theorem two_directed_everywhere : twoBase.model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := twoCat) true (0 : ℕ) fun U => by cases U <;> trivial

theorem two_directed : twoBase.model.DirectedArrows := two_directed_everywhere (𝟙 _)

/-- `symmetric-collapse-pair-and-point`: every arrow leads to the arrow into the point. -/
theorem pt_directed_everywhere : ptBase.model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := ptCat) true () fun U => by cases U <;> trivial

theorem pt_directed : ptBase.model.DirectedArrows := pt_directed_everywhere (𝟙 _)

/-- `symmetric-two-object-all-maps`: every arrow leads to `!`. -/
theorem allMaps_directed_everywhere : allMapsBase.model.DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := allMapsCat) true () fun _ => trivial

theorem allMaps_directed : allMapsBase.model.DirectedArrows := allMaps_directed_everywhere (𝟙 _)

end SymIdeal

namespace SymFull

/-- `symmetry-constrained-full-all-maps`: `c₀ ∘ h = c₀`. -/
theorem allMaps_directed_everywhere : (model allMaps).DirectedArrowsEverywhere := fun _ =>
  FunCat.directedAt_of_const (F := allMaps.cat) () (0 : Fin 3) fun _ => trivial

theorem allMaps_directed : (model allMaps).DirectedArrows := allMaps_directed_everywhere (𝟙 _)

/-- `symmetry-constrained-full-collapse`: `c₀ ∘ h = c₀`. -/
theorem permsCollapses_directed_everywhere : (model permsCollapses).DirectedArrowsEverywhere :=
  fun _ => FunCat.directedAt_of_const (F := permsCollapses.cat) () (0 : Fin 3) fun _ =>
    Or.inr ⟨0, fun _ => rfl⟩

theorem permsCollapses_directed : (model permsCollapses).DirectedArrows :=
  permsCollapses_directed_everywhere (𝟙 _)

/-- `symmetry-constrained-full-collapse`: a permutation sees every arrow, through its inverse,
and a collapse sees every collapse. -/
theorem permsCollapses_comparable_everywhere :
    (model permsCollapses).ComparableArrowsEverywhere := by
  intro V _
  have key : ∀ s t : FrameWorld V, Function.Bijective (FunCat.fn s.2) ∨
      (∃ i, ∀ x, FunCat.fn t.2 x = i) → s.Sees t := by
    rintro ⟨U, s⟩ ⟨T, t⟩ h
    obtain ⟨⟩ := U
    obtain ⟨⟩ := T
    rcases h with hs | ⟨i, hi⟩
    · let e := Equiv.ofBijective _ hs
      refine ⟨FunCat.arr (F := permsCollapses.cat) (i := ()) (j := ())
        (FunCat.fn t ∘ e.symm) (permsCollapses.arr_comp (Or.inl e.symm.bijective) t.2), ?_⟩
      exact FunCat.hom_ext (funext fun x => by
        show FunCat.fn t (e.symm (FunCat.fn s x)) = FunCat.fn t x
        rw [show FunCat.fn s x = e x from rfl, e.symm_apply_apply])
    · exact ⟨FunCat.arr (F := permsCollapses.cat) (i := ()) (j := ()) (fun _ => i)
        (Or.inr ⟨i, fun _ => rfl⟩), FunCat.hom_ext (funext fun x => (hi x).symm)⟩
  intro s t
  rcases s.2.2 with hs | ⟨i, hi⟩
  · exact Or.inl (key s t (Or.inl hs))
  · rcases t.2.2 with ht | ⟨j, hj⟩
    · exact Or.inr (key t s (Or.inl ht))
    · exact Or.inl (key s t (Or.inr ⟨j, hj⟩))

theorem permsCollapses_comparable : (model permsCollapses).ComparableArrows :=
  permsCollapses_comparable_everywhere (𝟙 _)

/-- An arrow of `permsCollapses` is a permutation or a constant. -/
theorem permsCollapses_cases {V U : permsCollapses.cat.Ob} (f : V ⟶ U) :
    Function.Bijective (FunCat.fn f) ∨ ∃ i : Fin 3, ∀ x, FunCat.fn f x = i := by
  obtain ⟨⟩ := V
  obtain ⟨⟩ := U
  exact f.2

/-- A constant of `Fin 3` is not a permutation. -/
theorem not_bijective_const {f : Fin 3 → Fin 3} (i : Fin 3) (hf : ∀ x, f x = i) :
    ¬ Function.Bijective f := fun hb =>
  absurd (hb.1 ((hf 0).trans (hf 1).symm)) (by decide)

/-- After a constant `c_i`, the arrow `c_j` is the image of `c_i` under the transposition of
`i` and `j`. -/
theorem permsCollapses_symImage_of_const {V : permsCollapses.cat.Ob} (s t : FrameWorld V)
    (hst : s.Sees t) (i : Fin 3) (hi : ∀ x, FunCat.fn s.2 x = i) :
    Premodel.SymImage (perms permsCollapses) s t := by
  obtain ⟨U, s⟩ := s
  obtain ⟨T, t⟩ := t
  obtain ⟨⟩ := U
  obtain ⟨⟩ := T
  obtain ⟨m, hm⟩ := hst
  revert m
  dsimp only
  intro m hm
  subst hm
  let g : Fin 3 → Fin 3 := Equiv.swap i (FunCat.fn m i)
  refine ⟨FunCat.arr (F := permsCollapses.cat) (i := ()) (j := ()) g
    (Or.inl (Equiv.swap i (FunCat.fn m i)).bijective), (Equiv.swap i (FunCat.fn m i)).bijective, ?_⟩
  refine Sigma.ext rfl (heq_of_eq (FunCat.hom_ext (funext fun x => ?_)))
  show FunCat.fn m (FunCat.fn s x) = g (FunCat.fn s x)
  rw [hi x]
  exact (Equiv.swap_apply_left (α := Fin 3) i (FunCat.fn m i)).symm

/-- After a permutation, an arrow through a permutation is its image. -/
theorem permsCollapses_symImage_of_bij {V : permsCollapses.cat.Ob} (s : FrameWorld V)
    {U : permsCollapses.cat.Ob} (m : s.1 ⟶ U) (hm : Function.Bijective (FunCat.fn m)) :
    Premodel.SymImage (perms permsCollapses) s (s.after m) := by
  obtain ⟨W', s⟩ := s
  obtain ⟨⟩ := W'
  obtain ⟨⟩ := U
  exact ⟨m, hm, rfl⟩

/-- `symmetry-constrained-full-collapse` has maximal members up to symmetry: a collapse in the
set, or else any permutation in it. -/
theorem permsCollapses_maxPreorderSym_everywhere :
    (model permsCollapses).MaximalPreorderUpToSymmetryEverywhere := by
  intro V _
  -- an arrow `t = m ∘ s` that is a permutation comes through a permutation
  have through : ∀ (s t : FrameWorld V), s.Sees t → Function.Bijective (FunCat.fn t.2) →
      Premodel.SymImage (perms permsCollapses) s t := by
    rintro ⟨U, s⟩ ⟨T, t⟩ ⟨m, hm⟩ ht
    obtain ⟨⟩ := U
    obtain ⟨⟩ := T
    revert m
    dsimp only at ht ⊢
    intro m hm
    subst hm
    have hms : Function.Surjective (FunCat.fn m) := fun y => by
      obtain ⟨x, hx⟩ := ht.2 y
      exact ⟨FunCat.fn s x, hx⟩
    have : Finite (permsCollapses.cat.X ()) := inferInstanceAs (Finite (Fin 3))
    exact permsCollapses_symImage_of_bij ⟨(), s⟩ m hms.bijective_of_finite
  refine ⟨perms permsCollapses, perms_symGroup _, ?_, ?_, ?_⟩
  · intro x s hs g hg
    exact symIdeal_domSym (De := permsCollapses.cat.De) .t V x s.1 PUnit.unit s.2 g hg hs
  · intro s t hst hts
    left
    rcases permsCollapses_cases s.2 with hs | ⟨i, hi⟩
    · rcases permsCollapses_cases t.2 with ht | ⟨j, hj⟩
      · exact through s t hst ht
      · -- `s = m' ∘ c_j` would be constant
        exfalso
        obtain ⟨m', hm'⟩ := hts
        refine not_bijective_const (FunCat.fn m' j) (fun x => ?_) hs
        rw [← hm']
        exact congrArg (FunCat.fn m') (hj x)
    · exact permsCollapses_symImage_of_const s t hst i hi
  · intro S ⟨s₀, hs₀⟩ _
    by_cases hc : ∃ s ∈ S, ∃ i : Fin 3, ∀ x, FunCat.fn s.2 x = i
    · obtain ⟨s, hs, i, hi⟩ := hc
      exact ⟨s, hs, fun t _ hst => permsCollapses_symImage_of_const s t hst i hi⟩
    · push Not at hc
      refine ⟨s₀, hs₀, fun t ht hst => through s₀ t hst ?_⟩
      rcases permsCollapses_cases t.2 with h | ⟨i, hi⟩
      · exact h
      · exact absurd hi (by simpa using hc t ht i)

theorem permsCollapses_maxPreorderSym : (model permsCollapses).MaximalPreorderUpToSymmetry :=
  permsCollapses_maxPreorderSym_everywhere (𝟙 _)

/-! #### All maps of three points: ranks -/

/-- The rank of a map of three points: the size of its range. -/
noncomputable def rank3 (f : Fin 3 → Fin 3) : ℕ := (Finset.univ.image f).card

theorem rank3_comp_le (m s : Fin 3 → Fin 3) : rank3 (m ∘ s) ≤ rank3 s := by
  classical
  unfold rank3
  rw [← Finset.image_image]
  exact Finset.card_image_le

/-- A map after `s` of the same rank is an image of `s` under a permutation: it is injective on
the range of `s`, and extends to a permutation. -/
theorem perm_of_rank3_eq {m s : Fin 3 → Fin 3} (h : rank3 (m ∘ s) = rank3 s) :
    ∃ g : Equiv.Perm (Fin 3), ∀ x, m (s x) = g (s x) := by
  classical
  have hinj : Set.InjOn m ↑(Finset.univ.image s) := by
    rw [← Finset.card_image_iff, Finset.image_image]
    exact h
  let e := hinj.bijOn_image.equiv m
  refine ⟨e.extendSubtype, fun x => ?_⟩
  have hx : s x ∈ (↑(Finset.univ.image s) : Set (Fin 3)) := by simp
  rw [Equiv.extendSubtype_apply_of_mem e _ hx]
  rfl

/-- In `symmetry-constrained-full-all-maps`, a world after `s` of the same rank is its image
under a permutation. -/
theorem allMaps_symImage {V : allMaps.cat.Ob} (s t : FrameWorld V) (hst : s.Sees t)
    (h : rank3 (FunCat.fn t.2) = rank3 (FunCat.fn s.2)) : Premodel.SymImage (perms allMaps) s t := by
  obtain ⟨U, s⟩ := s
  obtain ⟨T, t⟩ := t
  obtain ⟨⟩ := U
  obtain ⟨⟩ := T
  obtain ⟨m, hm⟩ := hst
  revert m
  dsimp only at h ⊢
  intro m hm
  subst hm
  obtain ⟨g, hg⟩ := perm_of_rank3_eq (m := FunCat.fn m) (s := FunCat.fn s) h
  refine ⟨FunCat.arr (F := allMaps.cat) (i := ()) (j := ()) g trivial, g.bijective, ?_⟩
  exact Sigma.ext rfl (heq_of_eq (FunCat.hom_ext (funext fun x => hg x)))

theorem allMaps_rank_le {V : allMaps.cat.Ob} (s t : FrameWorld V) (hst : s.Sees t) :
    rank3 (FunCat.fn t.2) ≤ rank3 (FunCat.fn s.2) := by
  obtain ⟨U, s⟩ := s
  obtain ⟨T, t⟩ := t
  obtain ⟨⟩ := U
  obtain ⟨⟩ := T
  obtain ⟨m, hm⟩ := hst
  revert m
  dsimp only
  intro m hm
  subst hm
  exact rank3_comp_le (FunCat.fn m) (FunCat.fn s)

/-- `symmetry-constrained-full-all-maps` has maximal members up to symmetry: a member of least
rank. -/
theorem allMaps_maxPreorderSym_everywhere :
    (model allMaps).MaximalPreorderUpToSymmetryEverywhere := by
  intro V _
  refine ⟨perms allMaps, perms_symGroup _, ?_, ?_, ?_⟩
  · intro x s hs g hg
    exact symIdeal_domSym (De := allMaps.cat.De) .t V x s.1 PUnit.unit s.2 g hg hs
  · intro s t hst hts
    exact Or.inl (allMaps_symImage s t hst
      (le_antisymm (allMaps_rank_le s t hst) (allMaps_rank_le t s hts)))
  · intro S hS _
    classical
    have hex : ∃ n, ∃ s ∈ S, rank3 (FunCat.fn s.2) = n :=
      let ⟨s, hs⟩ := hS
      ⟨_, s, hs, rfl⟩
    obtain ⟨s, hs, hsn⟩ := Nat.find_spec hex
    refine ⟨s, hs, fun t ht hst => allMaps_symImage s t hst
      (le_antisymm (allMaps_rank_le s t hst) ?_)⟩
    rw [hsn]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩

theorem allMaps_maxPreorderSym : (model allMaps).MaximalPreorderUpToSymmetry :=
  allMaps_maxPreorderSym_everywhere (𝟙 _)

end SymFull

/-! ### Dead ends up to symmetry

In a category of functions, a constant arrow `c` with value `v` at an object `T` out of which
every arrow returns to `T` is a dead end up to symmetry when, for every arrow `m` out of `T`, a
symmetry agrees with `m` at `v`: then `m ∘ c = g ∘ c`. -/

theorem FunCat.symImage_const {F : FunCat} {G : ∀ V : F.Ob, Set (V ⟶ V)} {W T : F.Ob}
    (c : W ⟶ T) (v : F.X T) (hc : ∀ x, FunCat.fn c x = v)
    (hT : ∀ (U : F.Ob) (_ : T ⟶ U), U = T)
    (hg : ∀ m : T ⟶ T, ∃ g ∈ G T, FunCat.fn g v = FunCat.fn m v) (t : FrameWorld W)
    (hst : FrameWorld.Sees ⟨T, c⟩ t) : Premodel.SymImage G ⟨T, c⟩ t := by
  obtain ⟨U, t⟩ := t
  obtain ⟨m, hm⟩ := hst
  have hU := hT U m
  subst U
  revert m
  dsimp only
  intro m hm
  subst hm
  obtain ⟨g, hgG, e⟩ := hg m
  refine ⟨g, hgG, Sigma.ext rfl (heq_of_eq (FunCat.hom_ext (funext fun x => ?_)))⟩
  show FunCat.fn m (FunCat.fn c x) = FunCat.fn g (FunCat.fn c x)
  rw [hc x, e]

/-- Its symmetric dead end, given symmetric propositions. -/
theorem FunCat.symmetricDeadEndAt {F : FunCat} {Sig : Signature} {B : Premodel Sig F.Ob}
    {G : ∀ V : F.Ob, Set (V ⟶ V)} (hG : SymGroup G) (hD : B.DomSym G) {W T : F.Ob}
    (c : W ⟶ T) (v : F.X T) (hc : ∀ x, FunCat.fn c x = v)
    (hT : ∀ (U : F.Ob) (_ : T ⟶ U), U = T)
    (hg : ∀ m : T ⟶ T, ∃ g ∈ G T, FunCat.fn g v = FunCat.fn m v) : B.SymmetricDeadEndAt W :=
  ⟨G, hG, fun x s hs g hgG => hD .t W x s.1 PUnit.unit s.2 g hgG hs, ⟨T, c⟩,
    FunCat.symImage_const c v hc hT hg⟩

namespace SymFull

/-- `symmetry-constrained-full-all-maps`: `c₀`, with `m ∘ c₀ = g ∘ c₀` for the transposition
`g` of `0` and `m 0`. -/
theorem allMaps_symmetricDeadEnd_everywhere : (model allMaps).SymmetricDeadEndEverywhere :=
  fun {V} _ => FunCat.symmetricDeadEndAt (F := allMaps.cat) (perms_symGroup _) symIdeal_domSym
    (W := V) (T := ()) (FunCat.arr (F := allMaps.cat) (i := V) (j := ()) (fun _ => (0 : Fin 3)) trivial)
    (0 : Fin 3) (fun _ => rfl) (fun _ _ => rfl) fun m =>
      ⟨FunCat.arr (F := allMaps.cat) (i := ()) (j := ()) (Equiv.swap (α := Fin 3) 0 (FunCat.fn m (0 : Fin 3))) trivial,
        (Equiv.swap (α := Fin 3) 0 (FunCat.fn m (0 : Fin 3))).bijective,
        Equiv.swap_apply_left (α := Fin 3) _ _⟩

theorem allMaps_symmetricDeadEnd : (model allMaps).SymmetricDeadEnd :=
  allMaps_symmetricDeadEnd_everywhere (𝟙 _)

/-- `symmetry-constrained-full-collapse`: likewise. -/
theorem permsCollapses_symmetricDeadEnd_everywhere :
    (model permsCollapses).SymmetricDeadEndEverywhere :=
  fun {V} _ => FunCat.symmetricDeadEndAt (F := permsCollapses.cat) (perms_symGroup _)
    symIdeal_domSym (W := V) (T := ())
    (FunCat.arr (F := permsCollapses.cat) (i := V) (j := ()) (fun _ => (0 : Fin 3))
      (Or.inr ⟨0, fun _ => rfl⟩))
    (0 : Fin 3) (fun _ => rfl) (fun _ _ => rfl) fun m =>
      ⟨FunCat.arr (F := permsCollapses.cat) (i := ()) (j := ())
          (Equiv.swap (α := Fin 3) 0 (FunCat.fn m (0 : Fin 3))) (Or.inl (Equiv.swap _ _).bijective),
        (Equiv.swap (α := Fin 3) 0 (FunCat.fn m (0 : Fin 3))).bijective,
        Equiv.swap_apply_left (α := Fin 3) _ _⟩

theorem permsCollapses_symmetricDeadEnd : (model permsCollapses).SymmetricDeadEnd :=
  permsCollapses_symmetricDeadEnd_everywhere (𝟙 _)

end SymFull

namespace SymIdeal

/-- A transposition of `1` and `v ≠ 0` fixes `0`. -/
theorem swap_one_fix {v : ℕ} (hv : v ≠ 0) : Equiv.swap 1 v 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hv)

/-- `symmetric-range-gap`: the constant `c₁`; every later arrow is a constant `c_{m 1}` with
`m 1 ≠ 0`, its image under the transposition of `1` and `m 1`, which fixes `0`. -/
theorem rangeGap_symmetricDeadEnd : (Base.toSym rangeGap).model.SymmetricDeadEnd := by
  refine FunCat.symmetricDeadEndAt (F := rangeGap.cat) (syms_symGroup rangeGap)
    (SymBase.model_domSym (S := Base.toSym _)) (W := ()) (T := ())
    (FunCat.arr (F := rangeGap.cat) (i := ()) (j := ()) (fun _ => (1 : ℕ)) (Or.inr fun _ => (one_ne_zero : (1 : ℕ) ≠ 0)))
    (1 : ℕ) (fun _ => rfl) (fun _ _ => rfl) fun m => ?_
  have hm : Ne (α := ℕ) (FunCat.fn m (1 : ℕ)) 0 := by
    rcases m.2 with ⟨hb, h0⟩ | h
    · exact fun e => absurd (hb.1 (e.trans h0.symm)) (by decide)
    · exact h 1
  have hg : rangeGap.Sym (Equiv.swap (1 : ℕ) (FunCat.fn m (1 : ℕ))) :=
    ⟨(Equiv.swap _ _).bijective, swap_one_fix hm⟩
  exact ⟨FunCat.arr (F := rangeGap.cat) (i := ()) (j := ()) _ (rangeGap.sym_arr hg), hg,
    Equiv.swap_apply_left (α := ℕ) _ _⟩

/-- `symmetric-range-gap-without-actuality`: likewise. -/
theorem rangeGapNoAct_symmetricDeadEnd : (Base.toSym rangeGapNoAct).model.SymmetricDeadEnd := by
  refine FunCat.symmetricDeadEndAt (F := rangeGapNoAct.cat) (syms_symGroup rangeGapNoAct)
    (SymBase.model_domSym (S := Base.toSym _)) (W := ()) (T := ())
    (FunCat.arr (F := rangeGapNoAct.cat) (i := ()) (j := ()) (fun _ => (1 : ℕ))
      (Or.inr fun _ => (one_ne_zero : (1 : ℕ) ≠ 0)))
    (1 : ℕ) (fun _ => rfl) (fun _ _ => rfl) fun m => ?_
  have hm : Ne (α := ℕ) (FunCat.fn m (1 : ℕ)) 0 := by
    rcases m.2 with ⟨-, h0⟩ | h
    · exact fun e => absurd ((h0 1).1 e) (by decide)
    · exact h 1
  have hg : rangeGapNoAct.Sym (Equiv.swap (1 : ℕ) (FunCat.fn m (1 : ℕ))) :=
    ⟨(Equiv.swap _ _).bijective, swap_one_fix hm⟩
  exact ⟨FunCat.arr (F := rangeGapNoAct.cat) (i := ()) (j := ()) _ (rangeGapNoAct.sym_arr hg), hg,
    Equiv.swap_apply_left (α := ℕ) _ _⟩

/-- `symmetric-two-object-unpinned`: a constant map into the second object, out of which every
arrow returns to it; a later arrow is another constant, its image under a transposition. -/
theorem two_symmetricDeadEnd_everywhere : twoBase.model.SymmetricDeadEndEverywhere := by
  intro V _
  refine FunCat.symmetricDeadEndAt (F := twoCat) twoSyms_symGroup (SymBase.model_domSym (S := twoBase))
    (W := V) (T := true)
    (FunCat.arr (F := twoCat) (i := V) (j := true) (fun _ => (0 : ℕ)) (by cases V <;> trivial))
    (0 : ℕ) (fun _ => rfl) (fun U m => ?_) fun m => ?_
  · cases U
    · exact m.2.elim
    · rfl
  · exact ⟨FunCat.arr (F := twoCat) (i := true) (j := true) (Equiv.swap (α := ℕ) 0 (FunCat.fn m (0 : ℕ)))
      trivial, (Equiv.swap (α := ℕ) _ _).bijective, Equiv.swap_apply_left (α := ℕ) _ _⟩

theorem two_symmetricDeadEnd : twoBase.model.SymmetricDeadEnd :=
  two_symmetricDeadEnd_everywhere (𝟙 _)

end SymIdeal

/-! ### Crossing persistent propositions in symmetric ideally full models

The arrows identifying two points form a proposition pinned down by the two points and symmetric
(indeed closed under every later arrow), so persistent. -/

section SymCrossing

variable {C : Type} [SmallCategory C] {De : C ⥤ Type} {G : ∀ V : C, Set (V ⟶ V)}
  {J : PinIdeal De} {Sig : Signature} {W₀ : C} {ne : ∀ W : C, Nonempty (De.obj W)}
  {I : ∀ c : Sig.Const, (SymT De G J (Sig.typeOf c)).obj W₀}

/-- The arrows identifying `a` and `b`, a persistent proposition. -/
theorem symIdeal_exists_identifying (a b : De.obj W₀) :
    ∃ x : (Premodel.symIdeal De G J W₀ ne I).Dom W₀ (.rel .t),
      (∀ s : FrameWorld W₀, (Premodel.symIdeal De G J W₀ ne I).Mem x s ↔
        De.map s.2 a = De.map s.2 b) ∧ (Premodel.symIdeal De G J W₀ ne I).PersistentProp x := by
  let F : Intension (SymT De G J) .t W₀ := {p | De.map p.2.2 a = De.map p.2.2 b}
  obtain ⟨x, hx⟩ := (mem_range_symIncl De G J .t W₀ F).2
    ⟨⟨{a, b}, J.finite ((Set.finite_singleton b).insert a), fun V h i ha => by
      ext ⟨U, u, m⟩
      show De.map (h ≫ m) a = De.map (h ≫ m) b ↔ De.map (i ≫ m) a = De.map (i ≫ m) b
      rw [Functor.map_comp_apply, Functor.map_comp_apply,
        Functor.map_comp_apply, Functor.map_comp_apply,
        ha a (Set.mem_insert _ _), ha b (Set.mem_insert_of_mem _ rfl)]⟩,
    fun V u k g _ hk => by
      show De.map (k ≫ g) a = De.map (k ≫ g) b
      rw [Functor.map_comp_apply, Functor.map_comp_apply]
      exact congrArg (De.map g) hk⟩
  have hmem : ∀ s : FrameWorld W₀, (Premodel.symIdeal De G J W₀ ne I).Mem x s ↔
      De.map s.2 a = De.map s.2 b := fun s => by
    change (⟨s.1, PUnit.unit, s.2⟩ : Tuple (SymT De G J) .t W₀) ∈ symIncl De G J .t W₀ x ↔ _
    rw [hx]
    exact Iff.rfl
  refine ⟨x, hmem, fun s t hst hs => ?_⟩
  rw [hmem] at hs ⊢
  revert hs
  apply hst.induction
  intro U m hs
  show De.map (s.2 ≫ m) a = De.map (s.2 ≫ m) b
  rw [Functor.map_comp_apply, Functor.map_comp_apply, hs]

/-- **Crossing persistent propositions**: the arrows identifying `a` and `b` and those
identifying `b` and `c`, given an arrow in each but not the other. -/
theorem symIdeal_crossing (a b c : De.obj W₀) (s t : FrameWorld W₀)
    (hs : De.map s.2 a = De.map s.2 b ∧ De.map s.2 b ≠ De.map s.2 c)
    (ht : De.map t.2 b = De.map t.2 c ∧ De.map t.2 a ≠ De.map t.2 b) :
    (Premodel.symIdeal De G J W₀ ne I).CrossingPersistentPropositions := by
  obtain ⟨x, hx, px⟩ := symIdeal_exists_identifying (G := G) (J := J) (ne := ne) (I := I) a b
  obtain ⟨y, hy, py⟩ := symIdeal_exists_identifying (G := G) (J := J) (ne := ne) (I := I) b c
  exact ⟨x, y, px, py, ⟨s, (hx s).2 hs.1, fun h => hs.2 ((hy s).1 h)⟩,
    ⟨t, (hy t).2 ht.1, fun h => ht.2 ((hx t).1 h)⟩⟩

/-- The arrows sending `a` into `E`, a proposition when every symmetry maps `E` into itself. -/
theorem symIdeal_exists_byAPoint (a : De.obj W₀) (E : ∀ V : C, Set (De.obj V))
    (hE : ∀ (V : C) (g : V ⟶ V), g ∈ G V → ∀ y ∈ E V, De.map g y ∈ E V) :
    ∃ x : (Premodel.symIdeal De G J W₀ ne I).Dom W₀ (.rel .t),
      (Premodel.symIdeal De G J W₀ ne I).ByAPoint x a E := by
  let F : Intension (SymT De G J) .t W₀ := {p | De.map p.2.2 a ∈ E p.1}
  obtain ⟨x, hx⟩ := (mem_range_symIncl De G J .t W₀ F).2
    ⟨⟨{a}, J.finite (Set.finite_singleton a), fun V h i ha => by
      ext ⟨U, u, m⟩
      show De.map (h ≫ m) a ∈ E U ↔ De.map (i ≫ m) a ∈ E U
      rw [Functor.map_comp_apply, Functor.map_comp_apply, ha a rfl]⟩,
    fun V u k g hg hk => by
      show De.map (k ≫ g) a ∈ E V
      rw [Functor.map_comp_apply]
      exact hE V g hg _ hk⟩
  refine ⟨x, fun s => ?_⟩
  change (⟨s.1, PUnit.unit, s.2⟩ : Tuple (SymT De G J) .t W₀) ∈ symIncl De G J .t W₀ x ↔ _
  rw [hx]
  exact Iff.rfl

/-- **Split by a point**, in a symmetric ideally full model: after every world come a world
sending `a` into `E` and one sending it outside. -/
theorem symIdeal_splitByAPoint (a : De.obj W₀) (E : ∀ V : C, Set (De.obj V))
    (hE : ∀ (V : C) (g : V ⟶ V), g ∈ G V → ∀ y ∈ E V, De.map g y ∈ E V)
    (h : ∀ s : FrameWorld W₀, (∃ t, s.Sees t ∧ De.map t.2 a ∈ E t.1) ∧
      ∃ t, s.Sees t ∧ De.map t.2 a ∉ E t.1) :
    (Premodel.symIdeal De G J W₀ ne I).SplitByAPoint := by
  obtain ⟨x, hx⟩ := symIdeal_exists_byAPoint (G := G) (J := J) (ne := ne) (I := I) a E hE
  refine ⟨x, a, E, hx, fun s => ?_⟩
  obtain ⟨⟨t, hst, ht⟩, ⟨t', hst', ht'⟩⟩ := h s
  exact ⟨⟨t, hst, (hx t).2 ht⟩, ⟨t', hst', fun h => ht' ((hx t').1 h)⟩⟩

end SymCrossing

/-- A map of `ℕ` merging `0` and `1`, and one merging `1` and `2`. -/
def mergeLow : ℕ → ℕ := fun n => n - 1

def mergeMid : ℕ → ℕ := fun n => if n ≤ 1 then n else n - 1

theorem mergeLow_surj : Function.Surjective mergeLow := fun y => ⟨y + 1, by simp [mergeLow]⟩

theorem mergeMid_surj : Function.Surjective mergeMid := fun y => by
  rcases y with _ | y
  · exact ⟨0, rfl⟩
  · exact ⟨y + 2, by simp only [mergeMid]; split_ifs <;> omega⟩

/-- The same two, shifted to omit `0` from their ranges. -/
def mergeLow' : ℕ → ℕ := fun n => n - 1 + 1

def mergeMid' : ℕ → ℕ := fun n => if n ≤ 1 then n + 1 else n

namespace SymIdeal

theorem allSurj_crossing : (Base.toSym allSurj).model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := allSurj.cat.De) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨(), FunCat.arr (F := allSurj.cat) (i := ()) (j := ()) mergeLow mergeLow_surj⟩
    ⟨(), FunCat.arr (F := allSurj.cat) (i := ()) (j := ()) mergeMid mergeMid_surj⟩
    ⟨rfl, by show ¬ (mergeLow 1 = mergeLow 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid 0 = mergeMid 1); decide⟩

end SymIdeal

namespace SymIdeal

/-- A symmetry of the collapse pair maps the pair into itself. -/
theorem pairPres_mem {f : ℕ → ℕ} (hf : PairPres f) {y : ℕ} (hy : y ∈ ({0, 1} : Set ℕ)) :
    f y ∈ ({0, 1} : Set ℕ) := by
  rcases hy with rfl | rfl <;> rcases hf with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

/-- `symmetric-collapse-pair-and-point`: `a = 0`, `E` the pair; after every world come the
constants `0` and `2` into the first object. -/
theorem pt_split : ptBase.model.SplitByAPoint := by
  let c : ∀ (U : ptCat.Ob) (v : ℕ), U ⟶ (false : Bool) := fun U v =>
    FunCat.arr (F := ptCat) (i := U) (j := false) (fun _ => v)
      (by cases U; exact Or.inr ⟨v, fun _ => rfl⟩; trivial)
  refine symIdeal_splitByAPoint (De := ptCat.De) (G := ptSyms) (W₀ := (false : Bool))
    (0 : ℕ) (fun V => match V with | false => ({0, 1} : Set ℕ) | true => ∅) ?_ fun s => ?_
  · intro V g hg y hy
    cases V
    · exact pairPres_mem hg.2 hy
    · exact hy.elim
  · exact ⟨⟨⟨false, s.2 ≫ c s.1 0⟩, s.sees_after _, Or.inl rfl⟩,
      ⟨⟨false, s.2 ≫ c s.1 2⟩, s.sees_after _, by
        show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 1)
        decide⟩⟩

/-- Collapsing `0` and `1` and sending `v` to `0`. -/
def collIn (v : ℕ) : ℕ → ℕ := fun n => n - max v 1

/-- Collapsing `0` and `1` to `2`. -/
def collOut : ℕ → ℕ := fun n => if n ≤ 1 then 2 else if n ≤ 3 then n - 2 else n - 1

theorem collIn_arr (v : ℕ) : collapsePair.Arr (collIn v) :=
  Or.inr ⟨fun y => ⟨y + max v 1, by simp [collIn]⟩, by simp only [collIn]; omega⟩

theorem collOut_arr : collapsePair.Arr collOut := by
  refine Or.inr ⟨fun y => ?_, rfl⟩
  rcases y with _ | _ | _ | y
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨y + 4, by simp only [collOut]; split_ifs <;> omega⟩

/-- `symmetric-collapse-pair`: `a = 0`, `E` the pair, which every symmetry preserves; after an
arrow with value `v` at `0`, a collapser sends `v` to `0`, and one after it to `2`. -/
theorem collapsePair_split : (Base.toSym collapsePair).model.SplitByAPoint := by
  refine symIdeal_splitByAPoint (De := collapsePair.cat.De) (G := syms collapsePair) (W₀ := ())
    (0 : ℕ) (fun _ => ({0, 1} : Set ℕ)) (fun V g hg y hy => pairPres_mem hg.2 hy) fun s => ?_
  obtain ⟨⟨⟩, h⟩ := s
  let v : ℕ := FunCat.fn h (0 : ℕ)
  let o : collapsePair.cat.Ob := ()
  let mIn : o ⟶ o := FunCat.arr (F := collapsePair.cat) (i := o) (j := o) (collIn v) (collIn_arr v)
  let mOut : o ⟶ o := FunCat.arr (F := collapsePair.cat) (i := o) (j := o) collOut collOut_arr
  refine ⟨⟨⟨(), h ≫ mIn⟩, ⟨mIn, rfl⟩, Or.inl ?_⟩, ⟨⟨(), h ≫ mIn ≫ mOut⟩, ⟨mIn ≫ mOut, rfl⟩, ?_⟩⟩
  · show collIn v v = 0
    simp only [collIn]
    omega
  · show ¬ (collOut (collIn v v) = 0 ∨ collOut (collIn v v) = 1)
    have : collIn v v = 0 := by simp only [collIn]; omega
    rw [this]
    decide

end SymIdeal

namespace SymIdeal

open Monoids in
/-- `symmetric-infinite-classes`: as for all surjections. -/
theorem infClasses_crossing : (Base.toSym infClasses).model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := infClasses.cat.De) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨(), FunCat.arr (F := infClasses.cat) (i := ()) (j := ()) mergeLow mergeLow_surj⟩
    ⟨(), FunCat.arr (F := infClasses.cat) (i := ()) (j := ()) mergeMid mergeMid_surj⟩
    ⟨rfl, by show ¬ (mergeLow 1 = mergeLow 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid 0 = mergeMid 1); decide⟩

open Monoids in
/-- `symmetric-collapse-pair`: the surjections merging `{0, 1, 2}`, and `{0, 1}` and `{2, 3}`. -/
theorem collapsePair_crossing : (Base.toSym collapsePair).model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := collapsePair.cat.De) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    ⟨(), FunCat.arr (F := collapsePair.cat) (i := ()) (j := ()) merge3 (Or.inr ⟨merge3_surj, rfl⟩)⟩
    ⟨(), FunCat.arr (F := collapsePair.cat) (i := ()) (j := ()) merge22
      (Or.inr ⟨merge22_surj, rfl⟩)⟩
    ⟨rfl, by show ¬ (merge3 2 = merge3 3); decide⟩
    ⟨rfl, by show ¬ (merge22 1 = merge22 2); decide⟩

open Monoids in
/-- `symmetric-collapse-pair-and-point`: likewise, at the first object. -/
theorem pt_crossing : ptBase.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := ptCat.De) (W₀ := (false : Bool)) (1 : ℕ) (2 : ℕ) (3 : ℕ)
    ⟨false, FunCat.arr (F := ptCat) (i := false) (j := false) merge3
      (Or.inl (Or.inr ⟨merge3_surj, rfl⟩))⟩
    ⟨false, FunCat.arr (F := ptCat) (i := false) (j := false) merge22
      (Or.inl (Or.inr ⟨merge22_surj, rfl⟩))⟩
    ⟨rfl, by show ¬ (merge3 2 = merge3 3); decide⟩
    ⟨rfl, by show ¬ (merge22 1 = merge22 2); decide⟩

/-- `symmetric-range-gap`: maps omitting `0`, merging `0, 1` and `1, 2`. -/
theorem rangeGap_crossing : (Base.toSym rangeGap).model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := rangeGap.cat.De) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨(), FunCat.arr (F := rangeGap.cat) (i := ()) (j := ()) mergeLow'
      (Or.inr fun _ => Nat.succ_ne_zero _)⟩
    ⟨(), FunCat.arr (F := rangeGap.cat) (i := ()) (j := ()) mergeMid'
      (Or.inr fun x => by simp only [mergeMid']; split_ifs <;> omega)⟩
    ⟨rfl, by show ¬ (mergeLow' 1 = mergeLow' 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid' 0 = mergeMid' 1); decide⟩

theorem rangeGapNoAct_crossing :
    (Base.toSym rangeGapNoAct).model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := rangeGapNoAct.cat.De) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨(), FunCat.arr (F := rangeGapNoAct.cat) (i := ()) (j := ()) mergeLow'
      (Or.inr fun _ => Nat.succ_ne_zero _)⟩
    ⟨(), FunCat.arr (F := rangeGapNoAct.cat) (i := ()) (j := ()) mergeMid'
      (Or.inr fun x => by simp only [mergeMid']; split_ifs <;> omega)⟩
    ⟨rfl, by show ¬ (mergeLow' 1 = mergeLow' 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid' 0 = mergeMid' 1); decide⟩

/-- `symmetric-two-object-all-maps`: maps of `ℕ` merging `0, 1` and `1, 2`. -/
theorem allMaps_crossing : allMapsBase.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := allMapsCat.De) (W₀ := (false : Bool)) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨false, FunCat.arr (F := allMapsCat) (i := false) (j := false) mergeLow trivial⟩
    ⟨false, FunCat.arr (F := allMapsCat) (i := false) (j := false) mergeMid trivial⟩
    ⟨rfl, by show ¬ (mergeLow 1 = mergeLow 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid 0 = mergeMid 1); decide⟩

/-- `symmetric-two-object-unpinned`: maps into the second object merging `0, 1` and `1, 2`. -/
theorem two_crossing : twoBase.model.CrossingPersistentPropositions :=
  symIdeal_crossing (De := twoCat.De) (W₀ := (false : Bool)) (0 : ℕ) (1 : ℕ) (2 : ℕ)
    ⟨true, FunCat.arr (F := twoCat) (i := false) (j := true) mergeLow trivial⟩
    ⟨true, FunCat.arr (F := twoCat) (i := false) (j := true) mergeMid trivial⟩
    ⟨rfl, by show ¬ (mergeLow 1 = mergeLow 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid 0 = mergeMid 1); decide⟩

end SymIdeal

namespace SymFull

/-- The map of three points merging `0` and `1`. -/
def mergeLow3 : Fin 3 → Fin 3 := fun i => if i.val ≤ 1 then 0 else 1

/-- The map of three points merging `1` and `2`. -/
def mergeMid3 : Fin 3 → Fin 3 := fun i => if i.val = 0 then 0 else 1

/-- `symmetry-constrained-full-all-maps`: maps of three points merging `0, 1` and `1, 2`. -/
theorem allMaps_crossing : (model allMaps).CrossingPersistentPropositions :=
  symIdeal_crossing (De := allMaps.cat.De) (W₀ := ()) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    ⟨(), FunCat.arr (F := allMaps.cat) (i := ()) (j := ()) mergeLow3 trivial⟩
    ⟨(), FunCat.arr (F := allMaps.cat) (i := ()) (j := ()) mergeMid3 trivial⟩
    ⟨rfl, by show ¬ (mergeLow3 1 = mergeLow3 2); decide⟩
    ⟨rfl, by show ¬ (mergeMid3 0 = mergeMid3 1); decide⟩

end SymFull

namespace SymIdeal

/-- The propositions of a symmetric ideally full model on one object, with the points the
natural numbers, are pinned down by finite sets. -/
theorem pinnedByNumbers_of_base (B : Base) :
    (Base.toSym B).model.PinnedByNumbers () (fun _ y => y) := by
  classical
  intro x
  obtain ⟨N, hN, hp⟩ := SymBase.finPinned (S := Base.toSym B) (.rel .t) x
  refine ⟨hN.toFinset, fun s t hst => ?_⟩
  obtain ⟨⟨⟩, s⟩ := s
  obtain ⟨⟨⟩, t⟩ := t
  have e := hp () s t fun n hn => hst n (hN.mem_toFinset.2 hn)
  have := congrArg (fun S : Intension (Base.toSym B).model.inner .t () =>
    (⟨(), PUnit.unit, 𝟙 (show (Base.toSym B).F.Ob from ())⟩ :
      Tuple (Base.toSym B).model.inner .t ()) ∈ S) e
  simp only [eq_iff_iff] at this
  exact this

/-- `symmetric-all-surjections`: for a finite set `N`, a surjection sending `N` to `0` is
settled on it: a later arrow sends `N` to `m 0`, as does the transposition of `0` and `m 0`
after it. -/
theorem allSurj_settling : (Base.toSym allSurj).model.SettlingArrows := by
  classical
  refine ⟨fun _ y => y, syms allSurj, syms_symGroup allSurj,
    fun x s hs g hg => SymBase.model_domSym (S := Base.toSym allSurj) .t () x s.1 PUnit.unit s.2 g hg hs,
    pinnedByNumbers_of_base allSurj, fun N => ?_⟩
  change Finset ℕ at N
  let K : ℕ := N.sup id
  let o : allSurj.cat.Ob := ()
  let h : o ⟶ o := FunCat.arr (F := allSurj.cat) (i := o) (j := o)
    (fun n : ℕ => n - K) fun y => ⟨y + K, by simp⟩
  refine ⟨⟨o, h⟩, fun t ht => ?_⟩
  revert ht
  apply FrameWorld.Sees.induction
  intro U m
  have hb : Function.Bijective (Equiv.swap (α := ℕ) 0 (FunCat.fn m (0 : ℕ))) :=
    (Equiv.swap (α := ℕ) _ _).bijective
  refine ⟨FunCat.arr (F := allSurj.cat) (i := o) (j := o) _ hb.2, hb, fun n hn => ?_⟩
  have hnK : (@id ℕ n) - K = 0 := Nat.sub_eq_zero_of_le (Finset.le_sup (f := id) hn)
  show FunCat.fn m ((@id ℕ n) - K) = Equiv.swap (α := ℕ) 0 (FunCat.fn m (0 : ℕ)) ((@id ℕ n) - K)
  rw [hnK]
  exact (Equiv.swap_apply_left (α := ℕ) _ _).symm

end SymIdeal

/-! ### The double retraction with free sites (`full-double-retraction-glued-constants`)

An arrow out of `W₀` is a word of generators, followed by `h` or not; a later arrow extends the
word. Two generators give two worlds with no common later world, and the words of even length
are split. -/

namespace DSObj

variable {G : Type}

/-- The word of an arrow out of `W₀`. -/
def word0 : ∀ {V : DSObj G}, ((DSObj.w0 : DSObj G) ⟶ V) → List G
  | .w0, u => (u : List G)
  | .w1, u => (u : List G)

/-- A later arrow extends the word. -/
theorem word0_comp : ∀ {V U : DSObj G} (f : (DSObj.w0 : DSObj G) ⟶ V) (m : V ⟶ U),
    ∃ v, word0 (f ≫ m) = word0 f ++ v
  | .w0, .w0, _, m => ⟨(m : List G), rfl⟩
  | .w0, .w1, _, m => ⟨(m : List G), rfl⟩
  | .w1, .w0, _, (_, v) => ⟨v, rfl⟩
  | .w1, .w1, f, none => ⟨[], (List.append_nil (word0 f)).symm⟩
  | .w1, .w1, _, some (_, v) => ⟨v, rfl⟩

/-- After any arrow comes one extending its word by a generator. -/
theorem exists_step : ∀ {V : DSObj G} (f : (DSObj.w0 : DSObj G) ⟶ V) (a : G),
    ∃ m : V ⟶ DSObj.w0, word0 (f ≫ m) = word0 f ++ [a]
  | .w0, _, a => ⟨gen a, rfl⟩
  | .w1, _, a => ⟨((false, [a]) : Bool × List G), rfl⟩

theorem word0_of_sees (s t : FrameWorld (DSObj.w0 : DSObj G)) (h : s.Sees t) :
    ∃ v, word0 t.2 = word0 s.2 ++ v := by
  apply h.induction
  intro U m
  exact word0_comp s.2 m

theorem undirectedAt {a b : G} (hab : a ≠ b) : UndirectedAt (DSObj.w0 : DSObj G) := by
  refine ⟨⟨_, gen a⟩, ⟨_, gen b⟩, fun u hsu htu => ?_⟩
  obtain ⟨v, hv⟩ := word0_of_sees _ u hsu
  obtain ⟨v', hv'⟩ := word0_of_sees _ u htu
  have e : a :: v = b :: v' := hv.symm.trans hv'
  exact hab (List.cons.inj e).1

theorem splitPropositionAt {Sig : Signature} {B : Premodel Sig (DSObj G)} (hF : B.Full) (a : G) :
    B.SplitPropositionAt DSObj.w0 := by
  obtain ⟨x, hx⟩ := hF.exists_mem _ {s | Even (word0 s.2).length}
  refine ⟨x, fun s => ?_⟩
  obtain ⟨m, hm⟩ := exists_step s.2 a
  have hs : s.Sees ⟨_, s.2 ≫ m⟩ := ⟨m, rfl⟩
  have hlen : (word0 (s.2 ≫ m)).length = (word0 s.2).length + 1 := by simp [hm]
  by_cases he : Even (word0 s.2).length
  · refine ⟨⟨_, FrameWorld.Sees.refl _, (hx _).2 he⟩, ⟨_, hs, fun h => ?_⟩⟩
    have := (hx _).1 h
    simp only [Set.mem_setOf_eq, hlen, Nat.even_add_one] at this
    exact this he
  · refine ⟨⟨_, hs, (hx _).2 ?_⟩, ⟨_, FrameWorld.Sees.refl _, fun h => he ((hx _).1 h)⟩⟩
    show Even (word0 (s.2 ≫ m)).length
    rw [hlen, Nat.even_add_one]
    exact he

end DSObj

namespace FreeMonoidMembers

/-- Two distinct sites of the double-retraction member. -/
theorem drs_ne : (⟨[], Term.top⟩ : DRS) ≠ ⟨[], Term.bot⟩ := by
  intro h
  cases h

theorem dr_undirected : doubleRetractionSites.model.UndirectedArrows := DSObj.undirectedAt drs_ne
theorem dr_undirected_somewhere : doubleRetractionSites.model.UndirectedArrowsSomewhere :=
  Premodel.UndirectedArrows.somewhere dr_undirected
theorem dr_incomparable : doubleRetractionSites.model.IncomparableArrows :=
  Premodel.UndirectedArrows.incomparableArrows dr_undirected
theorem dr_incomparable_somewhere : doubleRetractionSites.model.IncomparableArrowsSomewhere :=
  Premodel.IncomparableArrows.somewhere dr_incomparable
theorem dr_split : doubleRetractionSites.model.SplitProposition :=
  DSObj.splitPropositionAt (GluedData.full _) ⟨[], Term.top⟩
theorem dr_split_somewhere : doubleRetractionSites.model.SplitPropositionSomewhere :=
  Premodel.SplitProposition.somewhere dr_split

end FreeMonoidMembers

end Classicism.Meta.Intensional
