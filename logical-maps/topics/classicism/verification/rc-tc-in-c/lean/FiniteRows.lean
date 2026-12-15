import FinPower
import FutureRec
namespace Classicism.FiniteRows
open FinHist FinPower FutureRec
set_option linter.unusedSectionVars false
variable {ι α : Type} [Ty ι] [Ty α]

def finiteNow (X : Pred α) := ∃ A, small A ∧ ∀ x, A x ↔ X x
def tight (F : ι → Pred α) (H : Pred ι) :=
  ∀ i, H i → ∀ x y, F i x → F i y → x = y
def rangeOn (F : ι → Pred α) (H : Pred ι) (x : α) := ∃ i, H i ∧ F i x
def bounds (F : ι → Pred α) (H : Pred ι) :=
  tight F H → finiteNow (rangeOn F H)
variable (F : ι → Pred α) (H : Pred ι) (A : Pred α)

theorem transfer (X Y : Pred α) (d : finiteNow X) (w : ∀ x, X x ↔ Y x) :
    finiteNow Y := by
  obtain ⟨T,s,u⟩ := d
  exact ⟨T,s,fun x => (u x).trans (w x)⟩
theorem zero : bounds F nilH := by
  refine fun _ => ⟨nilH,smallZero,?_⟩
  exact fun _ => ⟨False.elim,fun h => h.elim fun _ d => d.1⟩
theorem grow (i : ι) (h : bounds F H) : bounds F (addH H i) := by
  intro k
  obtain ⟨T,d,w⟩ := h (fun j b => k j (Or.inl b))
  em_cases e : ∃ x, F i x
  · obtain ⟨x,u⟩ := e
    refine ⟨addH T x,smallAdd _ _ d,?_⟩
    intro y
    constructor
    · rintro (t|t)
      · obtain ⟨j,p,q⟩ := (w y).mp t
        exact ⟨j,Or.inl p,q⟩
      · exact ⟨i,Or.inr rfl,t.symm ▸ u⟩
    · rintro ⟨j,(b|b),q⟩
      · exact Or.inl ((w y).mpr ⟨j,b,q⟩)
      · rw [b] at q
        exact Or.inr (k i (Or.inr rfl) y x q u)
  · refine ⟨T,d,?_⟩
    intro y
    constructor
    · intro v
      obtain ⟨j,p,q⟩ := (w y).mp v
      exact ⟨j,Or.inl p,q⟩
    · rintro ⟨j,(b|b),q⟩
      · exact (w y).mpr ⟨j,b,q⟩
      · exact False.elim (e ⟨y,b ▸ q⟩)
theorem fromSmall (d : small H) : bounds F H :=
  recH d (bounds F) ⟨nec% (zero F),nec% (grow F)⟩
theorem fromFinite (d : finiteNow H) (k : tight F H) : finiteNow (rangeOn F H) := by
  obtain ⟨T,s,w⟩ := d
  refine transfer _ _ (fromSmall F T s (fun i t => k i ((w i).mp t))) ?_
  intro x
  exact ⟨fun h => h.elim fun i v => ⟨i,(w i).mp v.1,v.2⟩,
    fun h => h.elim fun i v => ⟨i,(w i).mpr v.1,v.2⟩⟩
def out (X : Pred α) (x : α) := X x ∧ ∀ y, X y → y = x
def entries (Z : Pred (Pred α)) := rangeOn out Z
theorem list (Z : Pred (Pred α)) (d : small Z) : finiteNow (entries Z) :=
  fromSmall out Z d (fun _ _ x _ t u => u.2 x t.1)

variable (Y : α → Pred ι)
def identifies := ∀ x y, A x → A y → (∀ i, H i → (Y x i ↔ Y y i)) → x = y
def inverse (I : Pred ι) (x : α) := A x ∧ shared H (Y x) I
theorem inverseTight (u : identifies H A Y) : tight (inverse H A Y) (power H) := by
  intro I _ x y p q
  refine u x y p.1 q.1 ?_
  intro i v
  exact ⟨fun b => ((q.2 i).mp ((p.2 i).mpr ⟨v,b⟩)).2,
    fun b => ((p.2 i).mp ((q.2 i).mpr ⟨v,b⟩)).2⟩
theorem inverseImage (d : small H) (x : α) :
    rangeOn (inverse H A Y) (power H) x ↔ A x := by
  constructor
  · exact fun h => h.elim fun _ t => t.2.1
  · intro v
    obtain ⟨Z,t,w⟩ := allParts (Y x) d
    exact ⟨Z,t,v,w⟩
theorem distinguish (d : small H) (u : identifies H A Y) : finiteNow A :=
  transfer _ _ (fromSmall _ _ (powerFin d) (inverseTight H A Y u)) (inverseImage H A Y d)

#classicism_check transfer zero grow fromSmall fromFinite list inverseTight inverseImage distinguish
#classicism_types transfer zero grow fromSmall fromFinite list inverseTight inverseImage distinguish
end Classicism.FiniteRows
