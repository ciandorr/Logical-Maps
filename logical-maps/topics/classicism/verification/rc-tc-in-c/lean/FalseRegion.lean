import OpenCone
namespace Classicism.FalseRegion
open FutureRec Blocks Switches LexOrder MaskTest LongWords MaskBasis Support OutputBlocks
open PersistentChain OrderedCovers Reaching OpenCone
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (g : Prop)
theorem onFailure (u : g) (v : ¬vicinity) (e : equivR E) (n : ¬TCFor E)
    (z : RC (OrderedCovers.Rel Prop)) (s : RC σ) (l : RC (OrderedCovers.Rel (D σ)))
    (B : D Prop) (h : ordered B) (w : wide B) :
    ∃ p : Prop, p ∧ ¬ordered (small (allAt σ) (g ∧ ¬p)) := by
  em_cases k : ∃ p : Prop, p ∧ ¬ordered (small (allAt σ) (g ∧ ¬p))
  · exact k
  · apply False.elim
    apply n
    apply LexOrder.tc E e
    apply throughWide g u v _ z s l B h w
    intro p a
    em_cases t : ordered (small (allAt σ) (g ∧ ¬p))
    · exact t
    · exact False.elim (k ⟨p,a,t⟩)
theorem longEnough (u : g) (v : ¬vicinity) (e : equivR E) (n : ¬TCFor E)
    (z : RC (OrderedCovers.Rel Prop)) (s : RC σ) (l : RC (OrderedCovers.Rel (D σ)))
    (rc : RC Prop) (A : D ι) (w : ordered A) (d : tooLong (allAt σ) A) :
    ∃ p : Prop, p ∧ ¬ordered (small (allAt σ) (g ∧ ¬p)) := by
  obtain ⟨B,o,k⟩ := wideOfLong A E e n s rc w d
  exact onFailure E g u v e n z s l B o k
theorem within (T : D ι) (l : everyFalse (allAt ι) g) :
    everyFalse T g := by
  intro p u
  apply suborder _ (l p u)
  exact fun Y h => modal_K _ _ (nec% (show (∀ x, Y x → T x ∧ g ∧ ¬p) →
    ∀ x, Y x → allAt ι x ∧ g ∧ ¬p from fun k x b => ⟨trivial,(k x b).2⟩)) h
def code (x : σ) : Seq σ := fun _ a => a = symb (fun y => y = x) True
theorem recover (x y : σ) (h : code x = code y) : x = y := by
  have f : code y True (symb (fun z => z = x) True) := by
    rw [← h]
    exact rfl
  have d := (symbolUnique (fun z => z = x) (fun z => z = y) True True f).1
  exact (Iff.of_eq (congrFun d x)).mp rfl
theorem descend (w : ordered (allAt (Seq σ))) : ordered (allAt σ) := by
  apply orderRange _ _ _ (fun a _ x => code x = a) w w
  constructor
  · exact fun x _ => ⟨code x,code x,trivial,trivial,rfl⟩
  · exact fun _ _ x y _ _ i j => recover x y (i.trans j.symm)
theorem required (u : g) (v : ¬vicinity) (e : equivR E) (n : ¬TCFor E)
    (z : RC (OrderedCovers.Rel Prop)) (s : RC σ) (rc : RC Prop)
    (m : RC (Table (Seq σ))) (j : RC (Seq σ)) (l : RC (OrderedCovers.Rel (D (Seq σ)))) :
    ∃ p : Prop, p ∧ ¬ordered (small (allAt (Seq σ)) (g ∧ ¬p)) := by
  em_cases k : ∃ p : Prop, p ∧ ¬ordered (small (allAt (Seq σ)) (g ∧ ¬p))
  · exact k
  · apply False.elim
    have h : everyFalse (allAt (Seq σ)) g := by
      intro p a
      em_cases t : ordered (small (allAt (Seq σ)) (g ∧ ¬p))
      · exact t
      · exact False.elim (k ⟨p,a,t⟩)
    obtain ⟨B,o,d⟩ := wideOfFalse E e n s rc v m g u (within g tape h)
    exact n (LexOrder.tc E e (descend (throughWide g u v h z j l B o d)))

#classicism_check onFailure longEnough within recover descend required
#classicism_types onFailure longEnough within recover descend required
end Classicism.FalseRegion
