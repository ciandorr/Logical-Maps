import ProductLevels
namespace Classicism.LevelTests
open MaskTest CurrentLevels ProductLevels GateWords Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
def base (B : D Prop) (x : σ) : Row σ := fun p a => B p ∧ a = x
def sect (B A : D Prop) := fun p => B p ∧ A p
def opp (A : D Prop) := fun p => ¬A p
variable (B : D Prop) (W : Prop → σ → D σ)
def first (x y : σ) := le (below W) (base B x) (base B y)
def test (x : σ) (A : D Prop) :=
  le (below W) (base (sect B A) x) (base B x)
def eventually (x y : σ) := ∃ u : Prop, u ∧
    ∀ p, B p → p → later p u → W p x y
theorem dom (x : σ) (p : Prop) : domR (base B x) p ↔ B p :=
  ⟨fun h => h.elim fun _ k => k.1,fun b => ⟨x,b,rfl⟩⟩
theorem pos (x : σ) (a : enough B) : positive (base B x) := by
  intro u t
  obtain ⟨p,i,j,k⟩ := a u t
  exact ⟨p,(dom B x p).mpr i,j,k⟩
theorem restrict (A : D Prop) (x : σ) (a : enough (sect B A)) :
    part (base B x) (base (sect B A) x) := by
  refine ⟨pos _ _ a,?_⟩
  intro p d b
  have v := (dom _ _ _).mp d
  exact ⟨fun k => ⟨v,k.2⟩,fun k => ⟨k.1.1,k.2⟩⟩
theorem eitherSide (d : inductionR (below W)) (A : D Prop) (x : σ)
    (a : enough (sect B A)) (b : enough (sect B (opp A))) :
    test B W x A ∨ test B W x (opp A) := by
  apply ProductLevels.split
  · exact d
  refine ⟨restrict B A x a,restrict B (opp A) x b,?_,?_⟩
  · exact fun p h k => ((dom _ _ _).mp k).2 ((dom _ _ _).mp h).2
  · intro p h
    have u := (dom _ _ _).mp h
    em_cases i : A p
    · exact Or.inl ((dom _ _ _).mpr ⟨u,i⟩)
    · exact Or.inr ((dom _ _ _).mpr ⟨u,i⟩)
theorem moves (x y : σ) (a : enough B) (v : eventually B W x y) :
    lt (below W) (base B x) (base B y) := by
  apply edge
  obtain ⟨u,t,k⟩ := v
  refine ⟨pos B y a,fun p => (dom B x p).trans (dom B y p).symm,u,t,?_⟩
  rintro p q j _ _ ⟨l,rfl⟩ ⟨_,rfl⟩
  exact k p l q j
theorem lose (d : inductionR (below W)) (A : D Prop) (x y : σ)
    (l : first B W y x) (a : enough (sect B A)) (v : eventually (sect B A) W x y) :
    ¬test B W y A := by
  intro h
  have k := lower W _ _ (restrict B A x a)
  have r := trans (below W) _ _ _ h (trans (below W) _ _ _ l k)
  exact excludes _ d _ _ r (moves _ W x y a v)

theorem forceSide (A : D Prop) (h : ¬enough (sect B A)) :
    ∃ u : Prop, u ∧ ∀ p, B p → p → later p u → ¬A p := by
  obtain ⟨u,i,j⟩ := failure _ h
  exact ⟨u,i,fun p b q k a => j p ⟨b,a⟩ q k⟩
def separate (x y : σ) := ∃ u : Prop, u ∧
   ∀ p, B p → p → later p u → W p x y ∨ W p y x
theorem opposing (d : inductionR (below W)) (a : enough B) (x y : σ)
    (s : separate B W x y) (i : first B W x y) (j : first B W y x) :
    ∃ A, enough (sect B A) ∧ enough (sect B (opp A)) ∧
        ¬test B W x (opp A) ∧ ¬test B W y A := by
  obtain ⟨u,t,k⟩ := s
  let A := fun p => W p x y
  have h : enough (sect B A) := by
    em_cases c : enough (sect B A)
    · exact c
    · obtain ⟨r,f,m⟩ := forceSide B A c
      apply False.elim
      apply excludes _ d _ _ i
      apply moves _ _ _ _ a
      refine ⟨u ∧ r,⟨t,f⟩,?_⟩
      intro p b q l
      exact (k p b q (link _ _ _ l (leftMeet _ _))).elim
        (fun z => False.elim (m p b q (link _ _ _ l (rightMeet _ _)) z)) id
  have g : enough (sect B (opp A)) := by
    em_cases c : enough (sect B (opp A))
    · exact c
    · obtain ⟨r,f,m⟩ := forceSide B (opp A) c
      apply False.elim
      apply excludes _ d _ _ j
      apply moves _ _ _ _ a
      refine ⟨r,f,?_⟩
      intro p b q l
      em_cases w : A p
      · exact w
      · exact False.elim (m p b q l w)
  have ny := lose B W d A x y j h ⟨u,t,fun _ b _ _ => b.2⟩
  have nx := lose B W d (opp A) y x i g ⟨u,t,
    fun p b q l => (k p b.1 q l).elim (fun z => False.elim (b.2 z)) id⟩
  exact ⟨A,h,g,nx,ny⟩
theorem compare (d : inductionR (below W)) (a : enough B) (x y : σ)
    (s : separate B W x y) (i : first B W x y) (j : first B W y x) :
    ∃ A, test B W x A ∧ ¬test B W y A := by
  obtain ⟨A,h,g,nx,ny⟩ := opposing B W d a x y s i j
  exact ⟨A,(eitherSide B W d A x h g).elim id (fun k' => False.elim (nx k')),ny⟩
theorem minimal (d : inductionR (below W)) (T : D σ) (h : ∃ x, T x) :
    ∃ x, T x ∧ ∀ y, T y → first B W x y := by
  obtain ⟨a,v⟩ := h
  let P := fun X => ∃ x, T x ∧ X = base B x
  obtain ⟨X,⟨x,t,e⟩,k⟩ := minimum _ d P ⟨base B a,a,v,rfl⟩
  subst X
  exact ⟨x,t,fun y l => k _ ⟨y,l,rfl⟩⟩

#classicism_check dom pos restrict eitherSide moves lose forceSide opposing compare minimal
#classicism_types dom pos restrict eitherSide moves lose forceSide opposing compare minimal
end Classicism.LevelTests
