import ListCodes
namespace Classicism.OrbitMasks
open FinHist FutureRec ListCodes Heights Uniform
set_option linter.unusedSectionVars false
variable {ι τ α : Type} [Ty ι] [Ty τ] [Ty α]
variable (P Q : ι → τ → Pred α) (x : ι) (y : τ)
def compare := ∀ a b, same (P a b) (Q a b)
theorem raw : later (compare P Q) (same (P x y) (Q x y)) :=
  nec% (show compare P Q → same (P x y) (Q x y) from fun t => t x y)
theorem agree : mask (compare P Q) (P x y) = mask (compare P Q) (Q x y) :=
  maskEqual _ _ _ (raw P Q x y)
theorem preserve (b : Prop) (k : later b (compare P Q)) :
    mask b (P x y) = mask b (Q x y) :=
  maskEqual _ _ _ (GuardCompare.narrow k (raw P Q x y))
variable (K : Pred α → Pred α)
def chosen (b : Prop) (z : α) := mask b (P x y) z ∧ K (mask b (P x y)) z
theorem existsPick (h : Selector K) (b : Prop) (u : b) (d : ∃ z, P x y z) :
    ∃ z, chosen P x y K b z ∧ P x y z := by
  obtain ⟨z,t⟩ := d
  obtain ⟨w,m,n,_⟩ := h (mask b (P x y)) ⟨z,u,t⟩
  exact ⟨w,⟨m,n⟩,m.2⟩
theorem forced (h : Selector K) (b : Prop) (k : later b (compare P Q))
    (a z : α) (t : chosen P x y K b a) (r : chosen Q x y K b z) : a = z := by
  obtain ⟨w,_,_,m⟩ := h (mask b (P x y)) ⟨a,t.1⟩
  have s := r.2
  rw [← preserve P Q x y b k] at s
  exact (m a t.2).trans (m z s).symm
theorem onCompare (h : Selector K) (a z : α)
    (t : chosen P x y K (compare P Q) a) (r : chosen Q x y K (compare P Q) z) :
    a = z := forced P Q x y K h _ (trueThere _) a z t r

#classicism_check raw agree preserve existsPick forced onCompare
#classicism_types raw agree preserve existsPick forced onCompare
end Classicism.OrbitMasks
