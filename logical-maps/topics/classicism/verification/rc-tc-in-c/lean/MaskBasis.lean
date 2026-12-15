import LocalMask
import FutureRec
namespace Classicism.MaskBasis
open Switches MaskTest LocalMask FutureRec
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Table (σ : Type) := σ → D σ → Prop
variable (g : Prop) (A : D σ) (B : Prop → Prop) (I : σ → Prop → σ → Prop)
def base := ∀ p : Prop, p → ∃ b : Prop, B b ∧ b ∧ □ (b → p)
def indexes := ∀ b, B b → ∀ x, ∃ i, I i b x ∧ ∀ c y, I i c y → b = c ∧ x = y
def piece (b : Prop) := localTo (g ∧ ¬b) A
def req (b : Prop) (F : Table σ) := lists F (piece g A b)
def fromFamily (K : (Table σ → Prop) → Table σ → Prop) (i : σ) (Y : D σ) :=
  ∃ b x F, I i b x ∧ K (req g A b) F ∧ F x Y
theorem covered (d : base B) (Y : D σ) (u : cell g A Y) :
    ∃ b : Prop, B b ∧ b ∧ piece g A b Y := by
  obtain ⟨b,k,t,w⟩ := d (coex Y A) u.1
  have f : (¬g → coex Y A) → (b → coex Y A) → ¬(g ∧ ¬b) → coex Y A := by
    intro h l v
    em_cases r : g
    · em_cases q : b
      · exact l q
      · exact False.elim (v ⟨r,q⟩)
    · exact h r
  exact ⟨b,k,t,modal_K _ _ (modal_K _ _ (nec% f) u.2) w⟩
variable (K : (Table σ → Prop) → Table σ → Prop)
theorem combine (d : base B) (e : indexes B I) (s : Selector K)
    (w : ∀ b, B b → b → ∃ F, req g A b F) :
    lists (fromFamily g A I K) (cell g A) := by
  intro Y v
  obtain ⟨b,k,t,r⟩ := covered g A B d Y v
  obtain ⟨F,f,h,l⟩ := s (req g A b) (w b k t)
  obtain ⟨x,p,q⟩ := f Y r
  obtain ⟨i,a,j⟩ := e b k x
  refine ⟨i,⟨b,x,F,a,h,p⟩,?_⟩
  rintro Z ⟨c,y,G,o,u,z⟩
  obtain ⟨m,n⟩ := j c y o
  subst c
  subst y
  rw [l G u] at z
  exact q Z z
theorem bigPiece (n : ¬vicinity) (u : g) (d : base B) (e : indexes B I)
    (rc : RC (Table σ)) :
    ∃ b : Prop, B b ∧ b ∧ ¬ ∃ F, req g A b F := by
  obtain ⟨L,t⟩ := hasSelector rc
  em_cases v : ∃ b : Prop, B b ∧ b ∧ ¬ ∃ F, req g A b F
  · exact v
  · apply False.elim
    apply impossible g A (fromFamily g A I L) n u
    apply combine g A B I L d e t
    intro b k l
    em_cases f : ∃ F, req g A b F
    · exact f
    · exact False.elim (v ⟨b,k,l,f⟩)

#classicism_check covered combine bigPiece
#classicism_types covered combine bigPiece
end Classicism.MaskBasis
