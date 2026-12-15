import SettledParts
namespace Classicism.PowerProxy
open Heights FinHist Uniform CriticalCut SettledParts
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (D X : Pred α)
def future (a : α) := poss g (part g D X ∧ X a)
def proxy := mask g D (future g D X)
def BF (α : Type) [Ty α] (g : Prop) :=
  ∀ Y : α → Prop, (∀ x, later g (Y x)) → later g (∀ x, Y x)
theorem test (u : g) (h : part g D X) (a : α) (t : D a) :
    X a ↔ future g D X a := by
  constructor
  · exact fun v => here u ⟨h,v⟩
  · intro v
    em_cases b : X a
    · exact b
    · have f : ¬X a → ¬(part g D X ∧ X a) := fun e c => e c.2
      exact False.elim (v (mpG (carry (nec% f)) ((h.2 a t).2 b)))
theorem recovers (w : later g (wi g D)) (h : part g D X) (u : g) :
    X = proxy g D X := by
  have k : g → part g D X → ∀ a, D a → (X a ↔ proxy g D X a) :=
    fun v m a b => ⟨fun d => ⟨⟨v,b⟩,(test g D X v m a b).mp d⟩,
      fun e => (test g D X v m a b).mpr e.2⟩
  exact position g D X _ (mpG (mpG (carry (nec% k)) (trueThere g))
    (persist g D X (now u w) h)) h.1
    (nec% (show ∀ a, proxy g D X a → g ∧ D a from fun _ => And.left))
theorem keepAt (w : wi g D) (a : α) (h : part g D X ∧ X a) :
    later g (part g D X ∧ X a) :=
  both (persist g D X w h.1) ((h.1.2 a ((box_elim h.1.1 a h.2).2)).1 h.2)
theorem possible (d : directed g) (w : later g (wi g D)) (a : α)
    (h : future g D X a) : later g (future g D X a) :=
  d _ (liftPoss (mpG (carry (nec% (show wi g D → part g D X ∧ X a →
    later g (part g D X ∧ X a) from fun m => keepAt g D X m a))) w) h)
theorem decided (d : directed g) (w : later g (wi g D)) (s : steady g D)
    (u : g) : part g D (proxy g D X) := by
  refine ⟨nec% (show ∀ a, proxy g D X a → g ∧ D a from fun _ => And.left),?_⟩
  intro a t
  constructor
  · exact fun e => both (both (trueThere g) (s a t)) (possible g D X d w a e.2)
  · intro k
    have j := byPoss (show ¬poss g (part g D X ∧ X a) from fun e => k ⟨⟨u,t⟩,e⟩)
    exact mpG (carry (nec% (show later g (¬(part g D X ∧ X a)) → ¬proxy g D X a from
      fun e h => h.2 e))) (again j)
theorem perInput (d : directed g) (w : later g (wi g D)) (s : steady g D)
    (u : g) (Y : Pred (Pred α)) (m : ∀ Z, part g D Z → later g (Y Z)) :
    later g (part g D X → Y X) := by
  have t : later g (wi g D) → g → Y (proxy g D X) → part g D X → Y X :=
    fun e f h b => (recovers g D X e b f).symm ▸ h
  exact mpG (mpG (mpG (carry (nec% t)) (again w)) (trueThere g))
    (m _ (decided g D X d w s u))
theorem power (d : directed g) (w : later g (wi g D)) (s : steady g D)
    (u : g) (b : BF (Pred α) g) : wi g (part g D) :=
  fun Y m => b (fun X => part g D X → Y X)
    (fun X => perInput g D X d w s u Y m)
#classicism_check test recovers keepAt possible decided perInput power
#classicism_types test recovers keepAt possible decided perInput power
end Classicism.PowerProxy
