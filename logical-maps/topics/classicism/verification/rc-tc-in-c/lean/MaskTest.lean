import Switches
namespace Classicism.MaskTest
open Switches
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev D (σ : Type) := σ → Prop
variable (A : D σ) (a : σ) (X Y : D σ) (p q : Prop)
def fixAt (Z : D σ) : D σ := fun x => (x = a ∧ A a) ∨ (x ≠ a ∧ Z x)
def bit (Z : D σ) := ¬ (Z a ↔ A a)
def testAt (r s : Prop) := r ∧ ¬◇ s
def encode (Z : D σ) (r s : Prop) : D σ := fun x =>
  (x = a ∧ ¬ (testAt r s ↔ A a)) ∨ (x ≠ a ∧ mix s A Z x)
theorem offMark (x : σ) (h : x ≠ a) : fixAt A a X x ↔ X x :=
  ⟨fun b => b.elim (fun u => False.elim (h u.1)) And.right,fun b => Or.inr ⟨h,b⟩⟩
theorem markSpec : bit A a (encode A a X p q) ↔ testAt p q := by
  constructor
  · intro k
    em_cases h : testAt p q
    · exact h
    · apply False.elim
      apply k
      constructor
      · intro b
        rcases b with ⟨_,w⟩|⟨w,_⟩
        · em_cases l : A a
          · exact l
          · exact False.elim (w ⟨fun t => False.elim (h t),fun t => False.elim (l t)⟩)
        · exact False.elim (w rfl)
      · exact fun b => Or.inl ⟨rfl,fun e => h (e.mpr b)⟩
  · intro h e
    em_cases k : A a
    · rcases e.mpr k with ⟨_,w⟩|⟨w,_⟩
      · exact w ⟨fun _ => k,fun _ => h⟩
      · exact w rfl
    · exact k (e.mp (Or.inl ⟨rfl,fun d => k (d.mp h)⟩))
theorem today (u : q) : coex (encode A a X p q) A := by
  intro x
  em_cases k : x = a
  · subst x
    em_cases h : encode A a X p q a ↔ A a
    · exact h
    · exact False.elim (((markSpec A a X p q).mp h).2 (dia_intro _ u))
  · exact ⟨fun t => t.elim (fun j => False.elim (k j.1))
      (fun j => (same q A X u x).mp j.2),
        fun t => Or.inr ⟨k,(same q A X u x).mpr t⟩⟩
theorem unmark : fixAt A a (encode A a X p q) = fixAt A a (mix q A X) := by
  apply intensionality
  have h : ∀ x, fixAt A a (encode A a X p q) x ↔ fixAt A a (mix q A X) x := by
    intro x
    constructor
    · rintro (k|⟨v,s|s⟩)
      · exact Or.inl k
      · exact False.elim (v s.1)
      · exact Or.inr s
    · rintro (k|l)
      · exact Or.inl k
      · exact Or.inr ⟨l.1,Or.inr l⟩
  exact nec% h
theorem atTest (u : testAt p q) :
    fixAt A a (encode A a X p q) = fixAt A a X := by
  rw [unmark A a X p q,revert q A X u.2]
theorem away (u : ◇ (testAt p q)) : encode A a X p q ≠ A := by
  intro e
  have h : encode A a X p q = A → ¬ testAt p q := by
    intro k z
    have t := (markSpec A a X p q).mpr z
    rw [k] at t
    exact t Iff.rfl
  exact not_dia_of_box_not _ (modal_K _ _ (nec% h) (necessity_of_identity _ _ e)) u

variable (P W : D σ → Prop)
def sample (Z : D σ) := coex Z A ∧ Z ≠ A ∧ □ (bit A a Z → P (fixAt A a Z))
def read (Z : D σ) := ∃ r : Prop, r ∧ ∀ s : Prop, s → ◇ (testAt r s) →
    W (encode A a Z r s)
theorem yes (u : q) (v : ◇ (testAt p q)) (h : □ (p → P (fixAt A a X))) :
    sample A a P (encode A a X p q) := by
  have f : (p → P (fixAt A a X)) →
      bit A a (encode A a X p q) → P (fixAt A a (encode A a X p q)) := by
    intro l d
    have t := (markSpec A a X p q).mp d
    rw [atTest A a X p q t]
    exact l t.1
  exact ⟨today A a X p q u,away A a X p q v,modal_K _ _ (nec% f) h⟩
theorem no (k : sample A a P (encode A a X p q)) :
    □ (testAt p q → P (fixAt A a X)) := by
  have f : (bit A a (encode A a X p q) → P (fixAt A a (encode A a X p q))) →
      testAt p q → P (fixAt A a X) := by
    intro h t
    have d := h ((markSpec A a X p q).mpr t)
    rw [atTest A a X p q t] at d
    exact d
  exact modal_K _ _ (nec% f) k.2.2
theorem recover (n : ¬vicinity) :
    read A a (sample A a P) X ↔ P (fixAt A a X) := by
  constructor
  · rintro ⟨r,u,k⟩
    em_cases h : P (fixAt A a X)
    · exact h
    · obtain ⟨s,v,b⟩ := anywhere _ n (And.intro u h)
      have m := dia_mono _ _ (nec% (show (r ∧ ¬P (fixAt A a X)) ∧ ¬◇s →
        testAt r s from fun t => ⟨t.1.1,t.2⟩)) b
      have l := no A a X r s P (k s v m)
      have f : (testAt r s → P (fixAt A a X)) → ¬((r ∧ ¬P (fixAt A a X)) ∧ ¬◇s) :=
        fun w t => t.1.2 (w ⟨t.1.1,t.2⟩)
      exact False.elim (not_dia_of_box_not _ (modal_K _ _ (nec% f) l) b)
  · intro h
    exact ⟨P (fixAt A a X),h,fun s u v => yes A a X _ s P u v
      (nec% (show P (fixAt A a X) → P (fixAt A a X) from id))⟩
theorem readEq (V : D σ → Prop)
    (h : ∀ Z, coex Z A → Z ≠ A → (W Z ↔ V Z)) :
    read A a W X → read A a V X := by
  rintro ⟨r,u,k⟩
  exact ⟨r,u,fun s v d => (h _ (today A a X r s v) (away A a X r s d)).mp (k s v d)⟩

theorem twice : fixAt A a (fixAt A a X) = fixAt A a X := by
  have k : ∀ z, fixAt A a (fixAt A a X) z ↔ fixAt A a X z := by
    intro z
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact h.2
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr ⟨h.1,Or.inr h⟩
  exact intensionality _ _ (nec% k)
def rest (Z : D σ) := coex Z A ∧ Z ≠ A
theorem noList (n : ¬vicinity) (H : D σ → D σ → Prop)
    (k : ∀ W : D σ → Prop, ∃ Z, fixAt A a Z = Z ∧ ∀ V, rest A V → (H Z V ↔ W V)) : False := by
  let J := fun Z => ¬ read A a (H Z) Z
  obtain ⟨Z,l,d⟩ := k (sample A a J)
  have f := recover A a Z J n
  rw [l] at f
  have b : read A a (H Z) Z → read A a (sample A a J) Z :=
    readEq A a Z _ _ (fun V m h => d V ⟨m,h⟩)
  have c : read A a (sample A a J) Z → read A a (H Z) Z :=
    readEq A a Z _ _ (fun V m h => (d V ⟨m,h⟩).symm)
  have v : J Z := fun i => f.mp (b i) i
  exact v (c (f.mpr v))
variable (F : σ → D σ → Prop)
def hit (Z V : D σ) := ∃ x, Z x ∧ F x V
def covers := ∀ V, rest A V → ∃ x, x ≠ a ∧ F x V ∧ ∀ W, F x W → V = W
def pre (W : D σ → Prop) (x : σ) := ∀ V, F x V → W V
theorem represent (k : covers A a F) (v : ∀ V, rest A V → ¬F a V) :
    ∃ Z, fixAt A a Z = Z ∧ ∀ V, rest A V → (hit F Z V ↔ W V) := by
  refine ⟨fixAt A a (pre F W),twice A a _,?_⟩
  intro V h
  constructor
  · rintro ⟨x,d,t⟩
    have z : x ≠ a := fun e => v V h (e ▸ t)
    exact (offMark A a _ x z).mp d V t
  · intro d
    obtain ⟨x,e,t,m⟩ := k V h
    exact ⟨x,(offMark A a _ x e).mpr (fun P u => m P u ▸ d),t⟩
theorem exclude (n : ¬vicinity) (k : covers A a F) (v : ∀ V, rest A V → ¬F a V) : False :=
  noList A a n (hit F) (fun B => represent A a B F k v)
def ontoClass := ∀ V, coex V A → ∃ x, F x V ∧ ∀ W, F x W → V = W
theorem noMap (n : ¬vicinity) : ¬ ontoClass A F := by
  intro t
  obtain ⟨b,u,d⟩ := t A (fun _ => Iff.rfl)
  have v : ∀ V, rest A V → ¬F b V := fun V s h => s.2 (d V h).symm
  apply exclude A b F n _ v
  intro V s
  obtain ⟨x,q,r⟩ := t V s.1
  exact ⟨x,fun e => v V s (e ▸ q),q,r⟩

#classicism_check offMark markSpec today unmark atTest away yes no recover readEq twice noList represent exclude noMap
#classicism_types offMark markSpec today unmark atTest away yes no recover readEq twice noList represent exclude noMap
end Classicism.MaskTest
