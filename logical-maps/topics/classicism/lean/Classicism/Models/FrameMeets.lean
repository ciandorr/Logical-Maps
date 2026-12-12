import Classicism.Models.FrameConditions
import Classicism.Models.FullActionModels
import Classicism.Models.GluedFreeMonoid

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

end Classicism.Meta.Intensional
