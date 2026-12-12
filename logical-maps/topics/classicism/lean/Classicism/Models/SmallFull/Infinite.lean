import Classicism.Models.SmallFull.Base
import Mathlib.Algebra.PresentedMonoid.Basic

/-!
# Small full action models on infinite categories

Members of the map's group `full-action-models` with infinitely many arrows:

- `full-two-object-chain-free-loop`: `h : W₀ → W₁` and the powers `sⁿ` of a loop at `W₁`, with
  `sⁿ ∘ h = h`, at `W₀` (`ChainLoop`);
- `full-free-loop-with-exit`: the powers `sⁿ` of a loop at `R` and an exit `f : R → T` with
  `f ∘ sⁿ = f`, at `R` (`LoopExit`);
- `full-infinite-s5`: one arrow between any two of the objects `ℕ` (`S5`);
- `full-monoid-ac-equals-bc`: the monoid `⟨a, b, c ∣ ac = bc⟩` (`ACBC`);
- `full-omega-chain-new-individuals`: the order `ℕ`, with the individuals `0, …, k` at `k`;
- `countable-terminal-fan-new-individual`: a root below countably many terminal objects
  (`Fan`), one individual at the root and two at each terminal, the root's going to the first;
- `countably-many-sections`: a retraction `j : s → r` with sections `fᵢ : r → s` (`i : ℕ`) and
  the idempotents `eᵢ = fᵢ ∘ j` (`Sections`), one individual at `r` and two at `s`, every section
  sending the one at `r` to the first.

The first four have one individual (the records' setting); the last three their own.

Added 11 December 2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.
-/

namespace Classicism.Meta.Intensional

open CategoryTheory FullActionModels

namespace SmallFull

/-! ### The chain with a free loop at its second object -/

/-- The objects `W₀` and `W₁` of the chain with a free loop. -/
inductive ChainLoop
  | w0
  | w1
  deriving DecidableEq

instance : Finite ChainLoop :=
  Finite.of_injective (fun X : ChainLoop => match X with | .w0 => false | .w1 => true)
    fun X Y => by cases X <;> cases Y <;> simp

/-- The arrows of the chain with a loop: `W₀ → W₁` the arrow `h`; `W₁ → W₁` the powers `sⁿ`, as
`n`; none from `W₁` to `W₀`. -/
def ChainLoopHom : ChainLoop → ChainLoop → Type
  | .w0, .w0 => Unit
  | .w0, .w1 => Unit
  | .w1, .w0 => Empty
  | .w1, .w1 => ℕ

def ChainLoopHom.id : ∀ X : ChainLoop, ChainLoopHom X X
  | .w0 => ()
  | .w1 => Nat.zero

/-- `sᵐ ; sⁿ = sᵐ⁺ⁿ` and `h ; sⁿ = h`. -/
def ChainLoopHom.comp : ∀ {X Y Z : ChainLoop}, ChainLoopHom X Y → ChainLoopHom Y Z → ChainLoopHom X Z
  | .w0, .w0, .w0, _, _ => ()
  | .w0, .w0, .w1, _, _ => ()
  | .w0, .w1, .w0, _, e => Empty.elim e
  | .w0, .w1, .w1, _, _ => ()
  | .w1, .w0, _, e, _ => Empty.elim e
  | .w1, .w1, .w0, _, e => Empty.elim e
  | .w1, .w1, .w1, m, n => Nat.add m n

instance : SmallCategory ChainLoop where
  Hom := ChainLoopHom
  id := ChainLoopHom.id
  comp := ChainLoopHom.comp
  id_comp := by
    intro X Y f
    cases X <;> cases Y
    all_goals first | rfl | exact Empty.elim f | exact Nat.zero_add (show ℕ from f)
  comp_id := by
    intro X Y f
    cases X <;> cases Y
    all_goals first | rfl | exact Empty.elim f
  assoc := by
    intro W X Y Z f g k
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
        | rfl
        | exact Empty.elim f
        | exact Empty.elim g
        | exact Empty.elim k
        | exact Nat.add_assoc (show ℕ from f) (show ℕ from g) (show ℕ from k)

/-- `full-two-object-chain-free-loop`, at `W₀`. -/
noncomputable abbrev chainLoopModel : Premodel Signature.pure ChainLoop := unitModel ChainLoop.w0

/-- The variant `individuals-fixed-infinite`: the individuals `ℕ`, fixed by every arrow. -/
noncomputable abbrev chainLoopNatModel : Premodel Signature.pure ChainLoop := natModel (ChainLoop.w0 : ChainLoop)

section
variable {D : ChainLoop ⥤ Type} {nD : ∀ W : ChainLoop, Nonempty (D.obj W)}
-- The conditions on arrows hold whatever the individuals.

/-- `h : W₀ → W₁`. -/
def chainLoopH : ChainLoop.w0 ⟶ ChainLoop.w1 := (() : ChainLoopHom .w0 .w1)

/-- The powers `sⁿ : W₁ → W₁`. -/
def chainLoopS (n : ℕ) : ChainLoop.w1 ⟶ ChainLoop.w1 := (n : ChainLoopHom .w1 .w1)

theorem chainLoop_nonidentity : (fullModel D (ChainLoop.w0 : ChainLoop) nD).NonidentityArrow :=
  nonidentity_of_ne _ _ _ chainLoopH (by decide)

theorem chainLoop_unretracted : (fullModel D (ChainLoop.w0 : ChainLoop) nD).UnretractedArrow :=
  unretracted _ _ _ chainLoopH fun m => Empty.elim m

/-- `h ; s⁰ = h ; s¹` with `s⁰ ≠ s¹`. -/
theorem chainLoop_nonepic : (fullModel D (ChainLoop.w0 : ChainLoop) nD).NonepicArrow :=
  ⟨ChainLoop.w1, ChainLoop.w1, chainLoopH, chainLoopS 0, chainLoopS 1,
    fun e => Nat.zero_ne_one e, rfl⟩

theorem chainLoop_isolated : (fullModel D (ChainLoop.w0 : ChainLoop) nD).ActualWorldIsolated :=
  isolated _ _ _ fun {V} i j _ => by
    cases V with
    | w0 => rfl
    | w1 => exact Empty.elim j

/-- Two arrows leave `W₀`: its identity and `h`. -/
theorem chainLoop_finitely_many : (fullModel D (ChainLoop.w0 : ChainLoop) nD).FinitelyManyPropositions :=
  finitely_many _ _ _ (by
    have : ∀ U : ChainLoop, Finite (ChainLoop.w0 ⟶ U) := fun U => by
      cases U <;> exact inferInstanceAs (Finite Unit)
    infer_instance)

end

/-! ### The free loop with an exit -/

/-- The objects `R` and `T` of the loop with an exit. -/
inductive LoopExit
  | r
  | t
  deriving DecidableEq

/-- The arrows of the loop with an exit: `R → R` the powers `sⁿ`, as `n`; `R → T` the exit `f`;
`T → T` the identity; none from `T` to `R`. -/
def LoopExitHom : LoopExit → LoopExit → Type
  | .r, .r => ℕ
  | .r, .t => Unit
  | .t, .r => Empty
  | .t, .t => Unit

def LoopExitHom.id : ∀ X : LoopExit, LoopExitHom X X
  | .r => Nat.zero
  | .t => ()

/-- `sᵐ ; sⁿ = sᵐ⁺ⁿ` and `sⁿ ; f = f`. -/
def LoopExitHom.comp : ∀ {X Y Z : LoopExit}, LoopExitHom X Y → LoopExitHom Y Z → LoopExitHom X Z
  | .r, .r, .r, m, n => Nat.add m n
  | .r, .r, .t, _, _ => ()
  | .r, .t, .r, _, e => Empty.elim e
  | .r, .t, .t, _, _ => ()
  | .t, .r, _, e, _ => Empty.elim e
  | .t, .t, .r, _, e => Empty.elim e
  | .t, .t, .t, _, _ => ()

instance : SmallCategory LoopExit where
  Hom := LoopExitHom
  id := LoopExitHom.id
  comp := LoopExitHom.comp
  id_comp := by
    intro X Y f
    cases X <;> cases Y
    all_goals first | rfl | exact Empty.elim f | exact Nat.zero_add (show ℕ from f)
  comp_id := by
    intro X Y f
    cases X <;> cases Y
    all_goals first | rfl | exact Empty.elim f
  assoc := by
    intro W X Y Z f g k
    cases W <;> cases X <;> cases Y <;> cases Z
    all_goals first
        | rfl
        | exact Empty.elim f
        | exact Empty.elim g
        | exact Empty.elim k
        | exact Nat.add_assoc (show ℕ from f) (show ℕ from g) (show ℕ from k)

/-- `full-free-loop-with-exit`, at `R`. -/
noncomputable abbrev loopExitModel : Premodel Signature.pure LoopExit := unitModel LoopExit.r

/-- The variant `individuals-fixed-infinite`: the individuals `ℕ`, fixed by every arrow. -/
noncomputable abbrev loopExitNatModel : Premodel Signature.pure LoopExit := natModel (LoopExit.r : LoopExit)

section
variable {D : LoopExit ⥤ Type} {nD : ∀ W : LoopExit, Nonempty (D.obj W)}
-- The conditions on arrows hold whatever the individuals.

/-- The exit `f : R → T`. -/
def loopExitF : LoopExit.r ⟶ LoopExit.t := (() : LoopExitHom .r .t)

theorem loopExit_nonidentity : (fullModel D (LoopExit.r : LoopExit) nD).NonidentityArrow :=
  nonidentity_of_ne _ _ _ loopExitF (by decide)

theorem loopExit_unretracted : (fullModel D (LoopExit.r : LoopExit) nD).UnretractedArrow :=
  unretracted _ _ _ loopExitF fun m => Empty.elim m

/-- `sⁿ ; sᵐ = 1` only for `n = m = 0`. -/
theorem loopExit_isolated : (fullModel D (LoopExit.r : LoopExit) nD).ActualWorldIsolated :=
  isolated _ _ _ fun {V} i j e => by
    cases V with
    | r =>
      have e' : (show ℕ from i) + (show ℕ from j) = 0 := e
      have hi : i = 𝟙 LoopExit.r := (by omega : (show ℕ from i) = 0)
      rw [hi]
    | t => exact Empty.elim j

/-- The powers of the loop are infinitely many arrows out of `R`. -/
theorem loopExit_infinitely_many : (fullModel D (LoopExit.r : LoopExit) nD).InfinitelyManyPropositions :=
  infinitely_many _ _ _ (sigma_infinite_of LoopExit.r (V := LoopExit.r) (inferInstanceAs (Infinite ℕ)))

/-- `sⁿ` has a retraction only for `n = 0`, and then only `s⁰`; nothing returns from `T`. -/
theorem loopExit_unique_retractions : (fullModel D (LoopExit.r : LoopExit) nD).UniqueRetractionsEverywhere := by
  intro V U _ k r r' e e'
  cases V <;> cases U
  · have e₁ : (show ℕ from k) + (show ℕ from r) = 0 := e
    have e₂ : (show ℕ from k) + (show ℕ from r') = 0 := e'
    exact (by omega : (show ℕ from r) = (show ℕ from r'))
  · exact Empty.elim r
  · exact Empty.elim k
  · rfl

end

/-! ### The infinite S5 model -/

/-- The objects `ℕ`, with exactly one arrow from each to each. -/
def S5 : Type := ℕ

instance : SmallCategory S5 where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

/-- An object of `S5`. -/
def S5.pt (n : ℕ) : S5 := n

/-- `full-infinite-s5`, at the object `0`. -/
noncomputable abbrev s5Model : Premodel Signature.pure S5 := unitModel (S5.pt 0)

/-- The variant `individuals-fixed-infinite`: the individuals `ℕ`, fixed by every arrow. -/
noncomputable abbrev s5NatModel : Premodel Signature.pure S5 := natModel (S5.pt 0 : S5)

section
variable {D : S5 ⥤ Type} {nD : ∀ W : S5, Nonempty (D.obj W)}
-- The conditions on arrows hold whatever the individuals.

theorem s5_invertible : (fullModel D (S5.pt 0 : S5) nD).InvertibleArrows := fun _ _ => ⟨(), rfl, rfl⟩

theorem s5_retractions : (fullModel D (S5.pt 0 : S5) nD).Retractions := fun _ => ⟨(), rfl⟩

theorem s5_unique_retractions : (fullModel D (S5.pt 0 : S5) nD).UniqueRetractionsEverywhere := fun _ _ _ _ _ _ => rfl

theorem s5_coherent : (fullModel D (S5.pt 0 : S5) nD).CoherentRetractions :=
  ⟨fun _ => (), fun _ => rfl, fun _ _ => rfl⟩

/-- The arrow to the object `1`, undone by the arrow back. -/
theorem s5_returning : (fullModel D (S5.pt 0 : S5) nD).ReturningArrow :=
  ⟨S5.pt 1, (), (), rfl, fun e => (show (1 : ℕ) ≠ 0 by decide) (congrArg Sigma.fst e)⟩

theorem s5_nonidentity : (fullModel D (S5.pt 0 : S5) nD).NonidentityArrow :=
  nonidentity_of_ne _ _ _ (V := S5.pt 1) () (show (1 : ℕ) ≠ 0 by decide)

/-- One arrow to each of the infinitely many objects. -/
theorem s5_infinitely_many : (fullModel D (S5.pt 0 : S5) nD).InfinitelyManyPropositions :=
  infinitely_many _ _ _ (Infinite.of_injective
    (fun n : ℕ => (⟨S5.pt n, ()⟩ : Σ U : S5, S5.pt 0 ⟶ U)) fun _ _ e => congrArg Sigma.fst e)

end

/-- With one individual every arrow is onto the individuals. -/
theorem s5_epic : s5Model.EpicArrows :=
  fun _ _ => ⟨⟨fun _ _ _ => rfl⟩, fun y => ⟨y, Subsingleton.elim (α := Unit) _ _⟩⟩

/-- With the individuals fixed by every arrow, likewise. -/
theorem s5Nat_epic : s5NatModel.EpicArrows :=
  fun _ _ => ⟨⟨fun _ _ _ => rfl⟩, fun y => ⟨y, rfl⟩⟩

/-! ### The monoid `⟨a, b, c ∣ ac = bc⟩` -/

/-- The relation `ac = bc`, the generators `a, b, c` being `0, 1, 2`. -/
def acbcRel (x y : FreeMonoid (Fin 3)) : Prop :=
  x = FreeMonoid.of 0 * FreeMonoid.of 2 ∧ y = FreeMonoid.of 1 * FreeMonoid.of 2

/-- The monoid `⟨a, b, c ∣ ac = bc⟩`. -/
abbrev ACBC : Type := PresentedMonoid acbcRel

namespace ACBC

/-- The generators. -/
def a : ACBC := PresentedMonoid.of acbcRel 0
def b : ACBC := PresentedMonoid.of acbcRel 1
def c : ACBC := PresentedMonoid.of acbcRel 2

theorem ac_eq_bc : a * c = b * c :=
  PresentedMonoid.mk_eq_mk_of_rel (rels := acbcRel) ⟨rfl, rfl⟩

/-- Word length, which the relation preserves. -/
def lenHom : ACBC →* Multiplicative ℕ :=
  PresentedMonoid.lift (fun _ => Multiplicative.ofAdd 1) (by
    rintro x y ⟨rfl, rfl⟩
    rfl)

def len (m : ACBC) : ℕ := Multiplicative.toAdd (lenHom m)

theorem len_mul (m n : ACBC) : len (m * n) = len m + len n := by
  simp [len, map_mul, toAdd_mul]

theorem len_gen (x : Fin 3) : len (PresentedMonoid.of acbcRel x) = 1 := rfl

theorem len_c : len c = 1 := rfl

theorem len_one : len 1 = 0 := by simp [len]

/-- Only the empty word has length `0`. -/
theorem eq_one_of_len (m : ACBC) (h : len m = 0) : m = 1 := by
  obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk m
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul x w _ =>
    exfalso
    have e : PresentedMonoid.mk acbcRel (FreeMonoid.of x * w) =
        PresentedMonoid.of acbcRel x * PresentedMonoid.mk acbcRel w := map_mul _ _ _
    rw [e, len_mul, len_gen] at h
    omega

theorem len_pow_a (n : ℕ) : len (a ^ n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, len_mul, ih]; rfl

/-- `a ≠ b`: in the maps on `Bool`, `id ∘ false = false ∘ false` with `id ≠ false`. -/
theorem a_ne_b : a ≠ b := by
  let g : Fin 3 → Function.End Bool := ![id, fun _ => false, fun _ => false]
  let φ : ACBC →* Function.End Bool := PresentedMonoid.lift g (by
    rintro x y ⟨rfl, rfl⟩
    funext t
    rfl)
  intro e
  have := congrFun (congrArg (fun m => (φ m : Bool → Bool)) e) true
  exact absurd this (by decide)

instance : Infinite ACBC :=
  Infinite.of_injective (fun n : ℕ => a ^ n) fun m n e => by
    have := congrArg len e
    simpa [len_pow_a] using this

end ACBC

/-- The variant `individuals-fixed-infinite` of `full-monoid-ac-equals-bc`. -/
noncomputable abbrev acbcNatModel : Premodel Signature.pure (SingleObj ACBC) :=
  natModel (SingleObj.star ACBC)

section
variable {D : SingleObj ACBC ⥤ Type} {nD : ∀ W : SingleObj ACBC, Nonempty (D.obj W)}
-- `MSet.model ACBC` is the full model with one individual; the conditions on arrows hold whatever
-- the individuals.

open ACBC in
/-- `c` has no retraction: `m ∘ c` is longer than `1`. -/
theorem acbc_unretracted : (fullModel D (SingleObj.star ACBC) nD).UnretractedArrow :=
  ⟨SingleObj.star ACBC, (c : SingleObj.star ACBC ⟶ SingleObj.star ACBC), fun m e => by
    have e' : (show ACBC from m) * c = 1 := e
    have := congrArg len e'
    rw [len_mul, len_c, len_one] at this
    omega⟩

open ACBC in
/-- `a ∘ c = b ∘ c` with `a ≠ b`. -/
theorem acbc_nonepic : (fullModel D (SingleObj.star ACBC) nD).NonepicArrow :=
  ⟨SingleObj.star ACBC, SingleObj.star ACBC, (c : SingleObj.star ACBC ⟶ SingleObj.star ACBC),
    (a : SingleObj.star ACBC ⟶ SingleObj.star ACBC), (b : SingleObj.star ACBC ⟶ SingleObj.star ACBC),
    a_ne_b, ac_eq_bc⟩

open ACBC in
theorem acbc_nonidentity : (fullModel D (SingleObj.star ACBC) nD).NonidentityArrow :=
  nonidentity_of_endo _ _ _ (c : SingleObj.star ACBC ⟶ SingleObj.star ACBC) fun e => by
    have := congrArg len (e.trans (SingleObj.id_as_one ACBC _))
    rw [len_c, len_one] at this
    omega

open ACBC in
/-- `m n = 1` only for `m = n = 1`, by length. -/
theorem acbc_isolated : (fullModel D (SingleObj.star ACBC) nD).ActualWorldIsolated :=
  isolated _ _ _ fun {V} i j e => by
    obtain rfl : V = SingleObj.star ACBC := Subsingleton.elim _ _
    have e' : (show ACBC from j) * (show ACBC from i) = 1 := e
    have hl := congrArg len e'
    rw [len_mul, len_one] at hl
    have hi : (show ACBC from i) = 1 := eq_one_of_len _ (by omega)
    have : i = 𝟙 _ := hi.trans (SingleObj.id_as_one ACBC _).symm
    rw [this]

open ACBC in
/-- Only `1` has a retraction, and only `1`. -/
theorem acbc_unique_retractions : (fullModel D (SingleObj.star ACBC) nD).UniqueRetractionsEverywhere := by
  intro V U _ k r r' e e'
  obtain rfl : V = SingleObj.star ACBC := Subsingleton.elim _ _
  obtain rfl : U = SingleObj.star ACBC := Subsingleton.elim _ _
  have one_of : ∀ x y : ACBC, x * y = 1 → x = 1 := fun x y h => by
    have hl := congrArg len h
    rw [len_mul, len_one] at hl
    exact eq_one_of_len _ (by omega)
  have h₁ : (show ACBC from r) = 1 :=
    one_of _ (show ACBC from k) (e.trans (SingleObj.id_as_one ACBC _))
  have h₂ : (show ACBC from r') = 1 :=
    one_of _ (show ACBC from k) (e'.trans (SingleObj.id_as_one ACBC _))
  exact h₁.trans h₂.symm

theorem acbc_infinitely_many : (fullModel D (SingleObj.star ACBC) nD).InfinitelyManyPropositions :=
  infinitely_many _ _ _ (sigma_infinite_of _ (V := SingleObj.star ACBC) (inferInstanceAs (Infinite ACBC)))

end

/-! ### The `ω`-chain with new individuals -/

/-- The individuals `0, …, k` at `k`. -/
def omegaS (k : ℕ) : Set ℕ := {x | x ≤ k}

theorem omegaS_mono : Monotone omegaS := fun _ _ h _ hx => le_trans hx h

def omegaDe : ℕ ⥤ Type := inclDe omegaS omegaS_mono

theorem omegaDe_ne : ∀ W : ℕ, Nonempty (omegaDe.obj W) := fun W => ⟨⟨0, Nat.zero_le W⟩⟩

/-- `full-omega-chain-new-individuals`, at `0`. -/
noncomputable abbrev omegaModel : Premodel Signature.pure ℕ := fullModel omegaDe 0 omegaDe_ne

theorem omega_isModel : omegaModel.IsModel := fullModel_isModel _ _ _
theorem omega_full : omegaModel.Full := fullModel_full _ _ _
theorem omega_isolated : omegaModel.ActualWorldIsolated := order_isolated _ _ _
theorem omega_unique_retractions : omegaModel.UniqueRetractionsEverywhere :=
  order_unique_retractions _ _ _
theorem omega_nonidentity : omegaModel.NonidentityArrow :=
  order_nonidentity _ _ _ (V := 1) (by decide)
theorem omega_unretracted : omegaModel.UnretractedArrow :=
  order_unretracted _ _ _ (V := 1) (by decide)
theorem omega_infinitely_many : omegaModel.InfinitelyManyPropositions :=
  infinitely_many _ _ _ (Infinite.of_injective
    (fun n : ℕ => (⟨n, homOfLE (Nat.zero_le n)⟩ : Σ U : ℕ, (0 : ℕ) ⟶ U))
    fun _ _ e => congrArg Sigma.fst e)

/-! ### The countable terminal fan with a new individual -/

/-- A root (`none`) below countably many terminal objects (`some n`). -/
def Fan : Type := Option ℕ

/-- The root. -/
def Fan.root : Fan := (none : Option ℕ)
/-- The `n`-th terminal object. -/
def Fan.leaf (n : ℕ) : Fan := (some n : Option ℕ)

instance : DecidableEq Fan := inferInstanceAs (DecidableEq (Option ℕ))

instance : PartialOrder Fan where
  le x y := x = Fan.root ∨ x = y
  le_refl _ := Or.inr rfl
  le_trans x y z := by
    intro hxy hyz
    rcases hxy with h | rfl
    · exact Or.inl h
    · exact hyz
  le_antisymm x y := by
    intro hxy hyx
    rcases hxy with rfl | rfl
    · rcases hyx with h | h <;> exact h.symm
    · rfl

/-- One individual (`false`) at the root, two at every terminal. -/
def fanS : Fan → Set Bool := fun x => if x = Fan.root then {false} else Set.univ

theorem fanS_mono : Monotone fanS := by
  rintro x y (rfl | rfl)
  · intro t ht
    by_cases hy : y = Fan.root
    · simpa [fanS, hy] using ht
    · simp [fanS, hy]
  · exact le_rfl

def fanDe : Fan ⥤ Type := inclDe fanS fanS_mono

theorem fanDe_ne : ∀ W : Fan, Nonempty (fanDe.obj W) := fun W =>
  ⟨⟨false, by by_cases h : W = Fan.root <;> simp [fanS, h]⟩⟩

/-- `countable-terminal-fan-new-individual`, at the root. -/
noncomputable abbrev fanModel : Premodel Signature.pure Fan := fullModel fanDe Fan.root fanDe_ne

theorem fan_isModel : fanModel.IsModel := fullModel_isModel _ _ _
theorem fan_full : fanModel.Full := fullModel_full _ _ _
/-- One arrow from the root to each of the infinitely many terminals. -/
theorem fan_infinitely_many : fanModel.InfinitelyManyPropositions :=
  infinitely_many _ _ _ (Infinite.of_injective
    (fun n : ℕ => (⟨Fan.leaf n, homOfLE (Or.inl rfl)⟩ : Σ U : Fan, Fan.root ⟶ U))
    fun _ _ e => Option.some_injective _ (congrArg Sigma.fst e))

/-! ### Countably many sections -/

/-- The objects `r` and `s`. -/
inductive Sections
  | r
  | s
  deriving DecidableEq

/-- The arrows: `r → r` the identity; `r → s` the sections `fᵢ`, as `i`; `s → r` the retraction
`j`; `s → s` the identity (`none`) and the idempotents `eᵢ = fᵢ ∘ j` (`some i`). -/
def SecHom : Sections → Sections → Type
  | .r, .r => Unit
  | .r, .s => ℕ
  | .s, .r => Unit
  | .s, .s => Option ℕ

def SecHom.id : ∀ X : Sections, SecHom X X
  | .r => ()
  | .s => (none : Option ℕ)

/-- Composition, first then second, from `j ∘ fᵢ = 1`: `fᵢ ; j = 1`, `fᵢ ; eₖ = fₖ`,
`j ; fᵢ = eᵢ`, `eᵢ ; j = j`, `eᵢ ; eₖ = eₖ`. -/
def SecHom.comp : ∀ {X Y Z : Sections}, SecHom X Y → SecHom Y Z → SecHom X Z
  | .r, .r, _, _, g => g
  | .r, .s, .r, _, _ => ()
  | .r, .s, .s, i, (none : Option ℕ) => i
  | .r, .s, .s, _, (some k : Option ℕ) => (k : ℕ)
  | .s, .r, .r, _, _ => ()
  | .s, .r, .s, _, i => (some (i : ℕ) : Option ℕ)
  | .s, .s, .r, _, _ => ()
  | .s, .s, .s, (none : Option ℕ), g => g
  | .s, .s, .s, (some i : Option ℕ), (none : Option ℕ) => (some i : Option ℕ)
  | .s, .s, .s, (some _ : Option ℕ), (some k : Option ℕ) => (some k : Option ℕ)

instance : SmallCategory Sections where
  Hom := SecHom
  id := SecHom.id
  comp := SecHom.comp
  id_comp := by
    intro X Y f
    cases X <;> cases Y <;> rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y <;> first | rfl | (cases (f : Option ℕ) <;> rfl)
  assoc := by
    intro W X Y Z f g k
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first
        | rfl
        | (cases (f : Option ℕ) <;> rfl)
        | (cases (g : Option ℕ) <;> rfl)
        | (cases (k : Option ℕ) <;> rfl)
        | (cases (f : Option ℕ) <;> cases (g : Option ℕ) <;> rfl)
        | (cases (g : Option ℕ) <;> cases (k : Option ℕ) <;> rfl)
        | (cases (f : Option ℕ) <;> cases (k : Option ℕ) <;> rfl)
        | (cases (f : Option ℕ) <;> cases (g : Option ℕ) <;> cases (k : Option ℕ) <;> rfl)

/-- The individuals: one at `r`, two at `s`. -/
def SecDe : Sections → Type
  | .r => Unit
  | .s => Bool

/-- Every section and every `eᵢ` sends to the first individual at `s`. -/
def secMap : ∀ {X Y : Sections}, SecHom X Y → SecDe X → SecDe Y
  | .r, .r, _, x => x
  | .r, .s, _, _ => (false : Bool)
  | .s, .r, _, _ => ()
  | .s, .s, (none : Option ℕ), x => x
  | .s, .s, (some _ : Option ℕ), _ => (false : Bool)

def secDe : Sections ⥤ Type where
  obj := SecDe
  map f := TypeCat.ofHom (secMap f)
  map_id X := by
    ext x
    cases X <;> rfl
  map_comp {X Y Z} f g := by
    ext x
    cases X <;> cases Y <;> cases Z <;>
      first
        | rfl
        | (cases (f : Option ℕ) <;> rfl)
        | (cases (g : Option ℕ) <;> rfl)
        | (cases (f : Option ℕ) <;> cases (g : Option ℕ) <;> rfl)

theorem secDe_ne : ∀ W : Sections, Nonempty (secDe.obj W)
  | .r => ⟨()⟩
  | .s => ⟨(false : Bool)⟩

/-- `countably-many-sections`, at `r`. -/
noncomputable abbrev sectionsModel : Premodel Signature.pure Sections :=
  fullModel secDe Sections.r secDe_ne

theorem sections_isModel : sectionsModel.IsModel := fullModel_isModel _ _ _
theorem sections_full : sectionsModel.Full := fullModel_full _ _ _

/-- The section `f₀`. -/
def secF (i : ℕ) : Sections.r ⟶ Sections.s := (i : SecHom .r .s)
/-- The retraction `j`. -/
def secJ : Sections.s ⟶ Sections.r := (() : SecHom .s .r)

theorem sections_nonidentity : sectionsModel.NonidentityArrow :=
  nonidentity_of_ne _ _ _ (secF 0) (by decide)

/-- Every arrow into `r` is the identity or `j`, so retractions are the unique arrows back. -/
theorem sections_retractions : sectionsModel.Retractions := by
  intro V k
  cases V
  · exact ⟨(() : SecHom .r .r), rfl⟩
  · exact ⟨secJ, rfl⟩

/-- Into `r` there is one arrow from each object, so any retractions are coherent. -/
theorem sections_coherent : sectionsModel.CoherentRetractions :=
  ⟨fun {V} _ => match V with
      | .r => (() : SecHom .r .r)
      | .s => (() : SecHom .s .r),
    fun {V} _ => by cases V <;> rfl, fun {V U} _ _ => by cases V <;> cases U <;> rfl⟩

/-- Out of `s` no arrow but the identity has a retraction (`j ; fᵢ = eᵢ`, `eᵢ ; x ≠ 1`); into
`r` there is one arrow from each object. -/
theorem sections_unique_retractions : sectionsModel.UniqueRetractionsEverywhere := by
  intro V U _ k r r' e e'
  cases V <;> cases U
  · rfl
  · rfl
  · exact (Option.some_ne_none _ (show (some (show ℕ from r) : Option ℕ) = none from e)).elim
  · have key : ∀ x y z : Option ℕ, SecHom.comp (X := .s) (Y := .s) (Z := .s) x y = (none : Option ℕ) →
        SecHom.comp (X := .s) (Y := .s) (Z := .s) x z = (none : Option ℕ) → y = z := by
      intro x y z hy hz
      cases x <;> cases y <;> cases z <;> simp_all [SecHom.comp]
    exact key k r r' e e'

/-- `f₀ ; 1 = f₀ ; e₀`, with `1 ≠ e₀`. -/
theorem sections_nonepic : sectionsModel.NonepicArrow :=
  ⟨Sections.s, Sections.s, secF 0, (none : Option ℕ), (some 0 : Option ℕ),
    fun e => Option.some_ne_none 0 (show (some 0 : Option ℕ) = none from e.symm), rfl⟩

/-- `f₀`, undone by `j`. -/
theorem sections_returning : sectionsModel.ReturningArrow :=
  ⟨Sections.s, secF 0, secJ, rfl, fun e => absurd (congrArg Sigma.fst e) (by decide)⟩

/-- The sections are infinitely many arrows out of `r`. -/
theorem sections_infinitely_many : sectionsModel.InfinitelyManyPropositions :=
  infinitely_many _ _ _ (sigma_infinite_of Sections.r (V := Sections.s) (inferInstanceAs (Infinite ℕ)))

end SmallFull

end Classicism.Meta.Intensional
