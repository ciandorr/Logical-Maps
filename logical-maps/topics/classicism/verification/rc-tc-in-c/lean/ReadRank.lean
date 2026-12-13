import Segments
namespace Classicism.ReadRank
open Forest Heights FinHist FutureRec CurrentHeight Contract
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g p q : Prop)
def readRank (x : Tree α) := rank p (cut g p) x
def agree (x y : Tree α) := readRank g p x = readRank g p y
variable (x y a b : Tree α)
theorem readLegal (s : later p g) : legal p (cut (α := α) g p) :=
  modal_K _ _ (nec% (cutLaws (α := α) g p)) (bare s)
theorem readEdge (s : later p g) (u : p) (h : prior g x y) :
    prior p (readRank g p x) (readRank g p y) :=
  rankLt p _ _ _ (readLegal g p s) ⟨u,h⟩
theorem lift (z : Tree (Tree α)) (h : prior p z (readRank g p x)) :
    ∃ y, prior g y x ∧ readRank g p y = z := by
  obtain ⟨y,j,t⟩ := liftRank p (cut g p) x z h
  exact ⟨y,j.2,t⟩
theorem back (s : later p g) (u : p) (d : agree g p x y) (l : prior g a x) :
    ∃ b, prior g b y ∧ agree g p a b := by
  have t := readEdge g p a x s u l
  unfold agree at d
  rw [d] at t
  obtain ⟨b,j,h⟩ := lift g p y _ t
  exact ⟨b,j,h.symm⟩
theorem initial (s : later p g) (u : p) (i : ready g x) :
    ready p (readRank g p x) := by
  refine ⟨isRank p _ _,?_⟩
  intro P w
  have t := GuardCompare.relWI s _ i.2 (fun y => P (readRank g p y))
    (fun y k => w _ (readEdge g p y x s u k))
  have j : (∀ y, segment g x y → P (readRank g p y)) →
      ∀ z, segment p (readRank g p x) z → P z := by
    intro e z h
    obtain ⟨y,l,rfl⟩ := lift g p x z h
    exact e _ l
  exact mpG (carry (nec% j)) t

def aligned (x : Tree α) := ∀ a, prior g a x → ∀ b, agree g p a b → agree g q b x → False
theorem separate (s : later p g) (t : later q g) (u : p) (v : q) :
    ∀ x : Tree α, aligned g p q x := by
  have o := BranchCore.ordinary (prior (α := α) g) (wellFounded g)
  suffices ∀ x : Tree α, True → aligned g p q x from fun x => this x True.intro
  apply o (aligned g p q)
  intro x _ f a l b d e
  obtain ⟨z,j,k⟩ := back g q x b a t v (Eq.symm e) l
  obtain ⟨r,n,m⟩ := back g p b a z s u (Eq.symm d) j
  exact f a l r n z (Eq.symm m) (Eq.symm k)
theorem coincide (s : later p g) (t : later q g) (u : p) (v : q)
    (l : prior g a x) (r : prior g b x) (d : agree g p a y) (e : agree g q b y) :
    a = b := by
  rcases (forestLaws g).2.1 _ _ _ l r with k|k|k
  · exact k
  · exact False.elim (separate g p q s t u v b a k y d (Eq.symm e))
  · exact False.elim (separate g q p t s v u a b k y e (Eq.symm d))
theorem apart (s : later p g) (t : later q g) (u : p) (v : q) (d : agree g p x y) :
    ¬ prior q (readRank g q x) (readRank g q y) := by
  intro k
  obtain ⟨b,l,e⟩ := lift g q y _ k
  exact separate g q p t s v u y b l x e d
theorem other (s : later p g) (t : later q g) (u : p) (v : q) (d : agree g p x y)
    (z : Tree (Tree α)) (i : prior q (readRank g q x) z) (j : prior q (readRank g q y) z) :
    agree g q x y := by
  rcases (forestLaws q).2.1 _ _ _ i j with k|k|k
  · exact k
  · exact False.elim (apart g p q x y s t u v d k)
  · exact False.elim (apart g p q y x s t u v (Eq.symm d) k)
#classicism_check readLegal readEdge lift back initial separate coincide apart other
#classicism_types readLegal readEdge lift back initial separate coincide apart other
end Classicism.ReadRank
