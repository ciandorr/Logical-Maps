import Protected
import HullGuard
namespace Classicism.FieldSplit
open FinHist Protected PersistentChain FutureRec FailedCell HullGuard
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (R : σ → Pred σ) (D : Pred σ)
def limit (x y : σ) := x = y ∨ D x ∧ D y ∧ R x y
theorem lawful (e : equivR R) : equivR (limit R D) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · rintro x y (a|a)
    · exact Or.inl a.symm
    · exact Or.inr ⟨a.2.1,a.1,e.2.1 _ _ a.2.2⟩
  · rintro x y z (a|a) b
    · rw [a]
      exact b
    · rcases b with h|h
      · rw [← h]
        exact Or.inr a
      · exact Or.inr ⟨a.1,h.2.1,e.2.2 _ _ _ a.2.2 h.2.2⟩
theorem restrictGood (e : equivR R) (j : TCFor (limit R D)) : good R D := by
  obtain ⟨T,t⟩ := j
  refine ⟨fun x => T x ∧ D x,?_,fun _ k => k.2,?_⟩
  · intro x y a b k
    obtain ⟨_,_,_,h⟩ := t x
    exact (h x ⟨Or.inl rfl,a.1⟩).symm.trans (h y ⟨Or.inr ⟨a.2,b.2,k⟩,b.1⟩)
  · intro x a
    obtain ⟨y,u,i,_⟩ := t x
    rcases u with k|k
    · rw [k]
      exact ⟨y,⟨i,k ▸ a⟩,e.1 y⟩
    · exact ⟨y,⟨i,k.2.1⟩,e.2.1 _ _ k.2.2⟩
variable (p : Prop) (G : Patch σ)
def protect (x : σ) (q : Prop) :=
  (¬D x ∧ q = True) ∨ ∃ r, G x r ∧ q = (p ∧ equivR R ∧ D x ∧ r)
theorem allPoints (e : equivR R) (u : p) (t : total G) :
    total (protect R D p G) := by
  intro x
  em_cases k : D x
  · obtain ⟨r,i,j⟩ := t x
    exact ⟨_,Or.inr ⟨r,i,rfl⟩,u,e,k,j⟩
  · exact ⟨True,Or.inl ⟨k,rfl⟩,trivial⟩
theorem readOff (x : σ) (k : D x) (q : Prop) (h : protect R D p G x q) :
    ∃ r, G x r ∧ q = (p ∧ equivR R ∧ D x ∧ r) :=
  h.elim (fun z => False.elim (z.1 k)) id
theorem change (x y : σ) (r s : Prop) :
    (p ∧ equivR R ∧ D x ∧ r) ∧ (p ∧ equivR R ∧ D y ∧ s) ∧ ¬ Q (limit R D) x y →
      p ∧ r ∧ s ∧ D x ∧ D y ∧ ¬R x y := by
  rintro ⟨⟨u,e,a,v⟩,⟨_,_,b,w⟩,l⟩
  have k := lawful _ D e
  refine ⟨u,v,w,a,b,?_⟩
  intro t
  have i : limit R D x y := Or.inr ⟨a,b,t⟩
  exact l (fun z => ⟨k.2.2 y x z (k.2.1 _ _ i),k.2.2 x y z i⟩)
theorem within (e : equivR R) (u : p) (t : total G)
    (rc : RC σ) (B : Pred Prop) (W : Prop → Pred Prop) (b : basis B W)
    (h : ¬good R D) :
    ∃ x y r s, D x ∧ D y ∧ R x y ∧ G x r ∧ G y s ∧ r ∧ s ∧
      ◇ (p ∧ r ∧ s ∧ D x ∧ D y ∧ ¬R x y) := by
  obtain ⟨x,y,i,q,w,a,j,c,l,z⟩ := either _ _ (lawful R D e) (allPoints R D p G e u t)
    rc B W b (fun v => h (restrictGood R D e v))
  rcases i with k|⟨d,f,m⟩
  · rw [k] at z
    have n : ¬ (q ∧ w ∧ ¬ Q (limit R D) y y) := fun b => b.2.2 (fun _ => Iff.rfl)
    exact False.elim (not_dia_of_box_not _ (nec% n) z)
  · obtain ⟨r,v,rfl⟩ := readOff R D p G x d q a
    obtain ⟨s,g,rfl⟩ := readOff R D p G y f w c
    exact ⟨x,y,r,s,d,f,m,v,g,j.2.2.2,l.2.2.2,dia_mono _ _ (nec% (change R D p x y r s)) z⟩

theorem inHull (e : equivR R) (u : p) (rc : RC σ) (B : Pred Prop)
    (W : Prop → Pred Prop) (b : basis B W) (h : ¬good R D)
    (H : Pred (Pred σ)) (l : small H) (L : Defs σ) (m : small L) :
    ∃ x y r s, D x ∧ D y ∧ R x y ∧ strong H p L x r ∧ strong H p L y s ∧
      r ∧ s ∧ ◇ (p ∧ r ∧ s ∧ D x ∧ D y ∧ ¬R x y) := by
  have t : total (strong H p L) := by
    intro x
    obtain ⟨r,v⟩ := existsStrong H p L x l m
    exact ⟨r,v,(keepsStrong H p L x r v u).1⟩
  exact within R D p _ e u t rc B W b h

#classicism_check lawful restrictGood allPoints readOff change within inHull
#classicism_types lawful restrictGood allPoints readOff change within inHull
end Classicism.FieldSplit
