import CurrentLevels
namespace Classicism.ProductLevels
open MaskTest CurrentLevels GateWords Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Row (σ : Type) := Prop → D σ
def domR (X : Row σ) (p : Prop) := ∃ x, X p x
def positive (X : Row σ) := enough (domR X)
def part (X Y : Row σ) := positive Y ∧
  ∀ p, domR Y p → ∀ a, X p a ↔ Y p a
def partition (X Y Z : Row σ) := part Z X ∧ part Z Y ∧
  (∀ p, domR X p → ¬domR Y p) ∧
  ∀ p, domR Z p → domR X p ∨ domR Y p
def cut (X : Row σ) (A : D Prop) (p : Prop) (a : σ) := A p ∧ X p a
def merge (X Y : Row σ) (p : Prop) (a : σ) := X p a ∨ Y p a
variable (W : Prop → σ → D σ)
def below (X Y : Row σ) :=
  positive Y ∧ (∀ p, domR X p ↔ domR Y p) ∧
  ∃ u : Prop, u ∧ ∀ p : Prop, p → later p u → ∀ a b, X p a → Y p b → W p a b
theorem down (X Y : Row σ) (k : below W X Y) : positive X := by
  intro u t
  obtain ⟨p,b,c,d⟩ := k.1 u t
  exact ⟨p,(k.2.1 p).mpr b,c,d⟩
theorem includes (X Y : Row σ) (m : part X Y) (p : Prop) (a : σ) (t : Y p a) : X p a :=
  (m.2 p ⟨a,t⟩ a).mpr t
theorem restricts : simulation (below W) part := by
  intro X Y m Z v
  let A := cut Z (domR Y)
  have e : ∀ p, domR A p ↔ domR Y p := by
    intro p
    constructor
    · rintro ⟨_,t,_⟩
      exact t
    · rintro ⟨a,t⟩
      obtain ⟨b,k⟩ := (v.2.1 p).mpr ⟨a,includes _ _ m p a t⟩
      exact ⟨b,⟨a,t⟩,k⟩
  obtain ⟨u,f,j⟩ := v.2.2
  have d : below W A Y :=
    ⟨m.1,e,u,f,fun p a b x y h k => j p a b x y h.2 (includes _ _ m p y k)⟩
  exact ⟨A,d,down W _ _ d,fun p i x => ⟨fun b => ⟨(e p).mp i,b⟩,fun b => b.2⟩⟩
theorem lower (X Y : Row σ) (k : part X Y) : le (below W) X Y :=
  ⟨part,restricts W,k⟩
theorem gluing (X Y Z : Row σ) (v : partition X Y Z) (A B : Row σ)
    (a : below W A X) (b : below W B Y) :
    ∃ C, below W C Z ∧ partition A B C := by

  let C := merge A B
  have n : ∀ p, domR A p → ¬domR B p :=
    fun p i j => v.2.2.1 p ((a.2.1 p).mp i) ((b.2.1 p).mp j)
  have e : ∀ p, domR C p ↔ domR Z p := by
    intro p
    constructor
    · rintro ⟨z,k|k⟩
      · obtain ⟨x,i⟩ := (a.2.1 p).mp ⟨z,k⟩
        exact ⟨x,includes _ _ v.1 p x i⟩
      · obtain ⟨x,i⟩ := (b.2.1 p).mp ⟨z,k⟩
        exact ⟨x,includes _ _ v.2.1 p x i⟩
    · intro t
      rcases v.2.2.2 p t with h|h
      · obtain ⟨x,i⟩ := (a.2.1 p).mpr h
        exact ⟨x,Or.inl i⟩
      · obtain ⟨x,i⟩ := (b.2.1 p).mpr h
        exact ⟨x,Or.inr i⟩
  have zpos : positive Z := by
    intro u t
    obtain ⟨p,⟨i,k⟩,f,g⟩ := v.1.1 u t
    exact ⟨p,⟨i,includes _ _ v.1 p i k⟩,f,g⟩
  refine ⟨C,⟨zpos,e,?_⟩,⟨down W _ _ a,?_⟩,
    ⟨down W _ _ b,?_⟩,n,?_⟩
  · obtain ⟨u,i,l⟩ := a.2.2
    obtain ⟨t,j,k⟩ := b.2.2
    refine ⟨u ∧ t,⟨i,j⟩,?_⟩
    rintro p q d z y (h|h) m
    · exact l p q (link _ _ _ d (leftMeet u t)) z y h
        ((v.1.2 p ((a.2.1 p).mp ⟨z,h⟩) y).mp m)
    · exact k p q (link _ _ _ d (rightMeet u t)) z y h
        ((v.2.1.2 p ((b.2.1 p).mp ⟨z,h⟩) y).mp m)
  · exact fun p i z => ⟨fun h => h.elim id (fun k => False.elim (n p i ⟨z,k⟩)),Or.inl⟩
  · exact fun p i z => ⟨fun h => h.elim (fun k => False.elim (n p ⟨z,k⟩ i)) id,Or.inr⟩
  · rintro p ⟨z,h|h⟩
    · exact Or.inl ⟨z,h⟩
    · exact Or.inr ⟨z,h⟩
theorem split (d : inductionR (below W)) (X Y Z : Row σ) (v : partition X Y Z) :
    le (below W) X Z ∨ le (below W) Y Z :=
  paired _ d partition (gluing W) Z X Y v

#classicism_check down includes restricts lower gluing split
#classicism_types down includes restricts lower gluing split
end Classicism.ProductLevels
