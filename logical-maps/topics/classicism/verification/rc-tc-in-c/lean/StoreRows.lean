import FinHist
namespace Classicism.StoreRows
open Heights FinHist
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
variable (W : Pred τ) (Y : ι → Pred τ)

def ok (H : Pred ι) (T : Pred (Pair ι τ)) :=
  (∀ x y, T (kv x y) → H x ∧ W y) ∧
  (∀ x y z, T (kv x y) → T (kv x z) → y = z) ∧
  (∀ p, T p → ∃ x y, p = kv x y)

def has (H : Pred ι) (T : Pred (Pair ι τ)) := ∀ x, H x → ∃ y, Y x y ∧ T (kv x y)
def born (H : Pred ι) (x : ι) := ∀ u, H u → u ≠ x

theorem readAdd (T : Pred (Pair ι τ)) (x : ι) (y : τ) (u : ι) (v : τ)
    (h : addH T (kv x y) (kv u v)) : T (kv u v) ∨ u = x ∧ v = y :=
  Or.elim h Or.inl (fun e => Or.inr (coords u v x y e))
theorem emptyOk : ok W (nilH : Pred ι) nilH :=
  ⟨fun _ _ h => False.elim h,fun _ _ _ h => False.elim h,fun _ h => False.elim h⟩
theorem addOk (H : Pred ι) (T : Pred (Pair ι τ)) (x : ι) (y : τ)
    (a : ok W H T) (b : born H x) (c : W y) :
    ok W (addH H x) (addH T (kv x y)) := by
  refine ⟨?_,?_,?_⟩
  · intro u v h
    rcases readAdd _ _ _ _ _ h with j|⟨e,f⟩
    · exact ⟨Or.inl (a.1 u v j).1,(a.1 u v j).2⟩
    · exact ⟨Or.inr e,f.symm ▸ c⟩
  · intro u v w d e
    rcases readAdd _ _ _ _ _ d with i|⟨i,j⟩
    · rcases readAdd _ _ _ _ _ e with m|⟨m,n⟩
      · exact a.2.1 u v w i m
      · exact False.elim (b u (a.1 u v i).1 m)
    · rcases readAdd _ _ _ _ _ e with m|⟨m,n⟩
      · exact False.elim (b u (a.1 u w m).1 i)
      · exact j.trans n.symm
  · rintro p (h|h)
    · exact a.2.2 p h
    · exact ⟨x,y,h⟩
theorem emptyHas : has Y nilH nilH := fun _ h => False.elim h
theorem addHas (H : Pred ι) (T : Pred (Pair ι τ)) (x : ι) (y : τ) (a : has Y H T) (c : Y x y) :
    has Y (addH H x) (addH T (kv x y)) := by
  rintro u (h|h)
  · obtain ⟨z,v,w⟩ := a u h
    exact ⟨z,v,Or.inl w⟩
  · rw [h]
    exact ⟨y,c,Or.inr rfl⟩

variable (g : Prop)
def records (H : Pred ι) :=
  ∃ T, small T ∧ later g (ok W H T) ∧ has Y H T
def supply (H : Pred ι) := ∀ x, H x → ∃ y, Y x y ∧ later g (W y)
def good (H : Pred ι) :=
  small H ∧ (rigidKeys g H → supply W Y g H → records W Y g H)
theorem start : good W Y g nilH :=
  ⟨smallZero,fun _ _ => ⟨nilH,smallZero,carry (nec% (emptyOk W)),emptyHas Y⟩⟩

theorem extend (H : Pred ι) (x : ι) (h : good W Y g H) : good W Y g (addH H x) := by
  refine ⟨smallAdd _ _ h.1,?_⟩
  intro r s
  obtain ⟨T,t,a,d⟩ := h.2 (rigidOld H x r) (fun u k => s u (Or.inl k))
  em_cases j : H x
  · rw [dup h.1 x j]
    exact ⟨T,t,a,d⟩
  · obtain ⟨y,f,p⟩ := s x (Or.inr rfl)
    exact ⟨addH T (kv x y),smallAdd _ _ t,
      mpG (mpG (mpG (carry (nec% (addOk W H T x y))) a) (fresh h.1 x j r)) p,
      addHas Y H T x y d f⟩

theorem table {H : Pred ι} (t : small H) (r : rigidKeys g H) (s : supply W Y g H) :
    records W Y g H :=
  (recH t (good W Y g) ⟨nec% (start W Y g),nec% (extend W Y g)⟩).2 r s

theorem lookup (H : Pred ι) (T : Pred (Pair ι τ)) (x : ι) (y : τ) (t : small T)
    (a : later g (ok W H T)) (j : T (kv x y)) :
    later g (T (kv x y) ∧ ∀ z, T (kv x z) → z = y) :=
  mpG (mpG (carry (nec% (show ok W H T → T (kv x y) →
    T (kv x y) ∧ ∀ z, T (kv x z) → z = y from
    fun o i => ⟨i,fun z p => o.2.1 x z y p i⟩))) a) (carry (immOf t _ j))

#classicism_check readAdd emptyOk addOk emptyHas addHas start extend table lookup
#classicism_types readAdd emptyOk addOk emptyHas addHas start extend table lookup
end Classicism.StoreRows
