import GuardChain
namespace Classicism.ChainReturn
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut CutSwitch JoinOrder BranchEnd
open Reaching PersistentOrder GuardChain
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c q : Prop) (A : D (N σ)) (r : N σ → D (N σ)) (x y z : N σ)
theorem guards (s : later q g) (l : later c q) (k : □ (keeps g c)) :
    later c (q = g) := by
  have m : later q g → later c q → keeps g c → c → q = g := by
    intro a b e u
    apply modalized_fregean
    exact modal_K _ _ (modal_K _ _ (nec% (show (q → g) → (g → q) → (q ↔ g) from
      fun f h => ⟨f,h⟩)) a) (GateWords.link _ _ _ (e u) b)
  exact mpG (mpG (mpG (mpG (carry (nec% m)) (carry (bare s))) (again l)) (carry k)) (trueThere c)
theorem back (l : later c q) (w : later c (q = g))
    (m : prior q z y) : forced g c z y :=
  mpG (mpG (carry (nec% (show q = g → prior q z y → prior g z y from
    fun i j => i ▸ j))) w) (guardEdge q c l _ _ m)
theorem into (s : later q g) (l : later c q) (k : □ (keeps g c)) (h : later c (y = x)) :
    eligible g c (segment q y) (prior q) x := by
  have w := guards g c q s l k
  constructor
  · intro i v
    exact mpG (mpG (carry (nec% (show y = x → prior g i y → prior g i x from
      fun a d => a ▸ d))) h) (back g c q y i l w v)
  · exact fun i j _ _ m => back g c q j i l w m
theorem order (y : N σ) : LexOrder.wo (segment q y) (prior q) :=
  ⟨⟨fun i _ => strict q i,fun a b d _ _ _ => (forestLaws q).1 a b d⟩,
    (cutBranch q y).2.2,BranchCore.wf _ _ (cutBranch q y).2.1 (fun a _ => wellFounded q a)⟩
def chainIn := ∃ B : D (N σ), ∃ t : N σ → D (N σ), LexOrder.wo B t ∧
    eligible g c B t x ∧ ∃ F : N σ → N σ, (∀ z, B z ↔ ∃ i, A i ∧ F i = z) ∧
      ∀ i j, A i → A j → r i j → t (F i) (F j)
theorem recover (k : □ (keeps g c)) (d : realizes g c A r x) : chainIn g c A r x := by
  obtain ⟨p,_,s,l,b,_,u,F,m⟩ := d
  exact ⟨_,_,order p b,into g c p x b s l k u,F,m⟩
theorem composeDepicts (B : D (N σ)) (t : N σ → D (N σ)) (F H : N σ → N σ)
    (d : (∀ z, B z ↔ ∃ i, A i ∧ F i = z) ∧ ∀ i j, A i → A j → r i j → t (F i) (F j))
    (m : depicts B t q y H) : depicts A r q y (fun i => H (F i)) := by
  constructor
  · intro z
    refine (m.1 z).trans ?_
    constructor
    · rintro ⟨u,v,h⟩
      obtain ⟨i,e,rfl⟩ := (d.1 u).mp v
      exact ⟨i,e,h⟩
    · rintro ⟨i,e,h⟩
      exact ⟨_,(d.1 _).mpr ⟨i,e,rfl⟩,h⟩
  · exact fun i j e f w => m.2 _ _ ((d.1 _).mpr ⟨i,e,rfl⟩)
      ((d.1 _).mpr ⟨j,f,rfl⟩) (d.2 i j e f w)
variable (K : D σ → D σ) (E : σ → D σ)
theorem equivalence (s : later c g) (k : □ (keeps g c)) (f : ¬c) (u : g)
    (a0 : ∃ a : σ, a = a) (v : BranchEnd.active g K E) (m : member g x)
    (b : boundedWO) (w : RC Prop) : realizes g c A r x ↔ chainIn g c A r x := by
  refine ⟨recover g c A r x k,?_⟩
  rintro ⟨B,t,o,d,F,j⟩
  obtain ⟨p,a,l,n,y,h,e,H,q⟩ := attain g c B t x K E s k f u a0 v m b o w d
  exact ⟨p,a,l,n,y,h,e,_,composeDepicts p A r y B t F H j q⟩

#classicism_check guards back into order recover composeDepicts equivalence
#classicism_types guards back into order recover composeDepicts equivalence
end Classicism.ChainReturn
