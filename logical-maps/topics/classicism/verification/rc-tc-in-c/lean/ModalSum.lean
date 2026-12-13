import Compression
namespace Classicism.ModalSum
open FutureRec
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
abbrev Label (ι τ : Type) := ι → (τ → τ → Prop) → τ → Prop
variable (r : ι → ι → Prop) (i : ι) (s : τ → τ → Prop) (a : τ)

def name : Label ι τ := fun j t b => j = i ∧ t = s ∧ b = a
theorem separate {j : ι} {t : τ → τ → Prop} {b : τ} (e : name i s a = name j t b) :
    i = j ∧ s = t ∧ a = b := by
  have u : name i s a i s a := ⟨rfl,rfl,rfl⟩
  rw [e] at u
  exact u

def lex (y z : Label ι τ) :=
  ∃ j t b k u d, y = name j t b ∧ z = name k u d ∧
    (trim r j k ∨ (j = k ∧ t = u ∧ trim u b d))
def inner (b : τ) := accessible (lex r) (name i s b)
def outer (k : ι) := ∀ (t : τ → τ → Prop) b, inner r k t b

theorem descend (u : ∀ j, trim r j i → outer (τ := τ) r j)
    (h : ∀ b, trim s b a → inner r i s b) :
    ∀ y, lex r y (name i s a) → accessible (lex r) y := by
  rintro y ⟨j,t,b,k,v,d,rfl,e,p⟩
  obtain ⟨rfl,rfl,rfl⟩ := separate i s a e
  rcases p with q|⟨rfl,rfl,z⟩
  · exact u j q t b
  · exact h b z
theorem innerStep (u : below (trim r) (outer (τ := τ) r) i) :
    ∀ b, below (trim s) (inner r i s) b → inner r i s b := by
  intro b t
  apply accProgress
  exact modal_K _ _ (modal_K _ _ (nec% (descend r i s b)) u) t
theorem outerStep : ∀ k, below (trim r) (outer (τ := τ) r) k → outer (τ := τ) r k :=
  fun k t v => trimInduction v (inner r k v)
    (modal_K _ _ (nec% (innerStep r k v)) (modal_four _ t))
theorem accessibleLex : accessible (lex r) (name i s a) :=
  trimInduction r (outer r) (nec% (outerStep (τ := τ) r)) i s a

theorem lexComparison (j : ι) (t : τ → τ → Prop) (b : τ) :
    lex r (name j t b) (name i s a) ↔ trim r j i ∨ (j = i ∧ t = s ∧ trim s b a) := by
  constructor
  · rintro ⟨l,w,c,k,v,d,f,e,p⟩
    obtain ⟨rfl,rfl,rfl⟩ := separate i s a e
    obtain ⟨rfl,rfl,rfl⟩ := separate j t b f
    exact p
  · exact fun h => ⟨j,t,b,i,s,a,rfl,rfl,h⟩

#classicism_check separate descend innerStep outerStep accessibleLex lexComparison
#classicism_types separate descend innerStep outerStep accessibleLex lexComparison
end Classicism.ModalSum
