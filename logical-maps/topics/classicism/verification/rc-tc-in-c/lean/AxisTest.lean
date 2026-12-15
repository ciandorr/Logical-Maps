import MissingCorner
namespace Classicism.AxisTest
open Heights PowerProxy Uniform
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α]
variable (G : α → Prop) (S : α → α → Prop)
def verify (x y z : α) := G z → S y z → S x z
def weak (x y : α) := G x ∧ G y ∧ ∀ z, verify G S x y z
def meet (x y w : α) := weak G S w x ∧ weak G S w y ∧ ¬ (S w x ∨ S w y)
def rule := ∀ x y, G x → G y → ¬ weak G S x y → ¬ weak G S y x →
    ∃ w, meet G S x y w
variable (c : Prop)
def old (x y : α) := later c (G x) ∧ later c (G y) ∧ ∀ z, later c (verify G S x y z)
theorem upgrade (b : BF α c) (x y : α) (h : old G S c x y) :
    later c (weak G S x y) := both h.1 (both h.2.1 (b _ h.2.2))
theorem failAt (x y z : α) (h : ¬ verify G S x y z) : ¬ weak G S x y :=
  fun w => h (w.2.2 z)
theorem forbid (x y w : α) (u : G w → (∀ z, verify G S w x z) →
    (∀ z, verify G S w y z) → S w x ∨ S w y) : ¬ meet G S x y w :=
  fun h => h.2.2 (u h.1.1 h.1.2.2 h.2.1.2.2)
theorem noBarcan (g : Prop) (l : later c g) (k : poss c True) (t : later c (rule G S))
    (x y a b : α) (d : later c (G x)) (e : later c (G y))
    (s : later c (¬ verify G S x y a)) (u : later c (¬ verify G S y x b))
    (n : ∀ w, later c (G w → (∀ z, verify G S w x z) → (∀ z, verify G S w y z) → S w x ∨ S w y)) :
    ¬ BF α g := by
  intro h
  have m := MissingCorner.restrict g c h l
  have f := mpG (carry (nec% (failAt G S x y a))) s
  have v := mpG (carry (nec% (failAt G S y x b))) u
  have r := m (fun w => ¬ meet G S x y w)
    (fun w => mpG (carry (nec% (forbid G S x y w))) (n w))
  apply k
  exact mpG (mpG (mpG (mpG (mpG (mpG (carry (nec% (show rule G S → G x → G y →
    ¬ weak G S x y → ¬ weak G S y x → (∀ w, ¬ meet G S x y w) → ¬True from
    fun o i j p q z _ => (o x y i j p q).elim fun w w' => z w w'))) t) d) e) f) v) r

#classicism_check upgrade failAt forbid noBarcan
#classicism_types upgrade failAt forbid noBarcan
end Classicism.AxisTest
