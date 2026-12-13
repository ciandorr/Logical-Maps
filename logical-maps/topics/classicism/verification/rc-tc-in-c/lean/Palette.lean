import FinClique
import FinOrder
namespace Classicism.Palette
open FinHist FinPower FinOrder FinClique
set_option linter.unusedSectionVars false
variable {δ τ : Type} [Ty δ] [Ty τ]
def proper (V U : Pred τ) := inside V U ∧ ¬inside U V
theorem strict (H : Pred (Pred τ)) : strictOn proper H := by
  constructor
  · exact fun _ _ k => k.2 k.1
  · intro x y z _ _ _ r s
    exact ⟨fun a t => r.1 a (s.1 a t),fun b => r.2 (fun a t => s.1 a (b a t))⟩
theorem peak (C : Pred τ) (f : small C) (P : Pred (Pred τ)) (p : P nilH) :
    ∃ S, power C S ∧ P S ∧ ∀ c, C c → ¬S c → ¬P (addH S c) := by
  have e : power C nilH := toPower f smallZero (fun _ z => False.elim z)
  obtain ⟨S,⟨h,k⟩,u⟩ := minPart proper (powerFin f) (strict _)
    (fun T => power C T ∧ P T) (fun _ d => d.1) ⟨nilH,e,p⟩
  refine ⟨S,h,k,?_⟩
  intro c l w b
  have i : inside C (addH S c) := fun a z =>
    z.elim (box_elim h.2 a) (fun t => t.symm ▸ l)
  exact u _ ⟨toPower f (smallAdd _ _ h.1) i,b⟩
    ⟨fun _ v => Or.inl v,fun d => w (d c (Or.inr rfl))⟩

variable (R : δ → Pred δ) (A : Pred δ) (C : Pred τ)
variable (L : τ → Pred δ) (B : τ → δ → Pred δ)
def edge (S : Pred τ) (x y : δ) := R x y ∧ ∀ c, S c → B c x y
def avoid (S : Pred τ) (x : δ) := A x ∧ ∀ c, S c → ¬ L c x
def part (c : τ) (x : δ) := A x ∧ L c x
def clear := ∀ S, power C S → large (edge R B S) A →
    large (edge R B S) (avoid A L S)
def compatible := ∀ c x y, R x y → L c x → L c y → B c x y

theorem addEdge (h : compatible R L B) (S : Pred τ) (c : τ)
    (k : large (edge R B S) (part A L c)) : large (edge R B (addH S c)) A := by
  apply weaken _ _ _ _ k (fun _ p => p.1)
  intro x y d e t
  refine ⟨t.1,?_⟩
  rintro i (z|z)
  · exact t.2 i z
  · rw [z]
    exact h c x y t.1 d.2 e.2
theorem start (n : replenish R A) :
    large (edge R B (nilH : Pred τ)) A :=
  weaken _ _ _ _ (many _ _ n) (fun _ t => t)
    (fun _ _ _ _ t => ⟨t,fun _ k => False.elim k⟩)
theorem improve (f : small C) (n : infinite δ) (u : ∀ x, ∃ c, C c ∧ L c x)
    (h : compatible R L B) (S : Pred τ)
    (k : large (edge R B S) (avoid A L S)) :
    ∃ c, C c ∧ ¬S c ∧ large (edge R B (addH S c)) A := by
  obtain ⟨V,v,b⟩ := allParts (fun c => ¬S c) f
  have w : inside (unionF (part A L) V) (avoid A L S) := by
    intro x t
    obtain ⟨c,y,z⟩ := u x
    exact ⟨c,(b c).mpr ⟨y,fun j => t.2 c j z⟩,t.1,z⟩
  obtain ⟨c,j,l⟩ := oneColor _ (part A L) v.1 n
    (weaken _ _ _ _ k w (fun _ _ _ _ t => t))
  exact ⟨c,((b c).mp j).1,((b c).mp j).2,addEdge R A L B h S c l⟩
theorem defeat (f : small C) (n : infinite δ) (u : ∀ x, ∃ c, C c ∧ L c x)
    (h : compatible R L B) (b : clear R A C L B) (r : replenish R A) : False := by
  obtain ⟨S,k,t,z⟩ := peak C f (fun S => large (edge R B S) A) (start R A B r)
  obtain ⟨c,i,j,l⟩ := improve R A C L B f n u h S (b S k t)
  exact z c i j l

def test (S : Pred τ) (P : Pred τ → τ → Prop) (c : τ) :=
  ∃ Z, power S Z ∧ P Z c ∧ ¬Z c

theorem diagonal (S : Pred τ) (s : small S) (P : Pred τ → τ → Prop)
    (u : ∀ U V c, power S U → power S V → S c → P U c → P V c → U = V) :
    ∃ U, power S U ∧ ∀ c, S c → ¬P U c := by
  obtain ⟨Z,z,k⟩ := allParts (test S P) s
  refine ⟨Z,z,?_⟩
  intro c d h
  have f : ¬Z c := by
    intro y
    obtain ⟨T,t,p,j⟩ := ((k c).mp y).2
    exact j (u Z T c z t d h p ▸ y)
  exact f ((k c).mpr ⟨d,Z,z,h,f⟩)

#classicism_check strict peak addEdge start improve defeat diagonal
#classicism_types strict peak addEdge start improve defeat diagonal
end Classicism.Palette
