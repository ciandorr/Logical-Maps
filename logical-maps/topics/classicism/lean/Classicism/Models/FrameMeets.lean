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
      exact Equiv.swap_apply_left _ _⟩,
    ⟨Equiv.swap (g 0) 1, by
      show Equiv.swap (g 0) 1 (g 0) ≠ 0
      rw [Equiv.swap_apply_left]
      decide⟩⟩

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

end Classicism.Meta.Intensional
