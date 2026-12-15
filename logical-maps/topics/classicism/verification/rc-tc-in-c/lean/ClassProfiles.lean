import ManyLevels
namespace Classicism.ClassProfiles
open MaskTest Switches FailedCell PersistentChain CoverLift
set_option linter.unusedSectionVars false
variable {σ τ : Type} [Ty σ] [Ty τ]
variable (E : σ → D σ) (T : D σ) (G : σ → D τ)
def injects := ∀ x y, T x → T y → E x y → coex (G x) (G y) → x = y
def profiles (x : σ) (a : D τ) := ∃ y, T y ∧ E x y ∧ coex a (G y)
def rangeP (A : D (D τ)) := ∃ x, T x ∧ A = profiles E T G x
theorem refl (x : σ) : coex (G x) (G x) := fun _ => Iff.rfl
theorem same (e : equivR E) (x y : σ) (h : E x y) :
    coex (profiles E T G x) (profiles E T G y) := by
  intro a
  constructor
  · rintro ⟨z,t,b,c⟩
    exact ⟨z,t,e.2.2 _ _ _ (e.2.1 _ _ h) b,c⟩
  · rintro ⟨z,t,b,c⟩
    exact ⟨z,t,e.2.2 _ _ _ h b,c⟩
variable (K : D (D τ) → D (D τ)) (V : D (D (D τ)))
def kept (x : σ) :=
  T x ∧ ∃ A a, V A ∧ coex A (profiles E T G x) ∧ K A a ∧ coex a (G x)
theorem unique (e : equivR E) (s : FutureRec.Selector K) (i : injects E T G)
    (v : single coex V) : single E (kept E T G K V) := by
  rintro x y ⟨d,A,a,m,l,t,c⟩ ⟨f,H,b,n,p,u,g⟩ h
  have eq := v A H m n (fun z => (l z).trans
    ((same E T G e x y h z).trans (p z).symm))
  subst H
  obtain ⟨_,_,_,k⟩ := s A ⟨G x,(l _).mpr ⟨x,d,e.1 x,refl G x⟩⟩
  have ab := (k a t).trans (k b u).symm
  subst b
  exact i x y d f h (fun z => (c z).symm.trans (g z))
theorem transfer (e : equivR E) (rc : FutureRec.RC (D τ)) (i : injects E T G)
    (d : doable coex (rangeP E T G)) : doable E T := by
  obtain ⟨S,s⟩ := FutureRec.hasSelector rc
  obtain ⟨U,v,m⟩ := d
  refine ⟨kept E T G S U,unique E T G S U e s i v,?_⟩
  intro x t
  obtain ⟨A,f,c⟩ := m _ ⟨x,t,rfl⟩
  obtain ⟨a,h,k,_⟩ := s A ⟨G x,(c _).mpr ⟨x,t,e.1 x,refl G x⟩⟩
  obtain ⟨y,u,b,g⟩ := (c a).mp h
  exact ⟨y,⟨u,A,a,f,fun z => (c z).trans (same E T G e x y b z),k,g⟩,e.2.1 _ _ b⟩

open CurrentLevels LevelTests OrbitLevels GuardSize ProductLevels
variable (B : D Prop) (W : Prop → σ → D σ)
def negligible (x : σ) (A : D Prop) := ¬(enough (sect B A) ∧ test B W x A)
def incompatible (I J : D (D Prop)) := ∃ A, I (opp A) ∧ J A
theorem different (e : equivR E) (d : inductionR (below W)) (a : enough B)
    (s : ∀ x y, T x → T y → E x y → x ≠ y → separate B W x y)
    (x y : σ) (i : bottomPart W B E T x) (j : bottomPart W B E T y)
    (m : E x y) (v : x ≠ y) :
    incompatible (negligible B W x) (negligible B W y) ∧
    ¬coex (negligible B W x) (negligible B W y) := by
  obtain ⟨A,u,w,n,k⟩ := opposing B W d a x y (s x y i.1 j.1 m v)
    (i.2 y j.1 m) (j.2 x i.1 (e.2.1 _ _ m))
  have ny : negligible B W y A := fun h => k h.2
  refine ⟨⟨A,fun h => n h.2,ny⟩,?_⟩
  intro g
  exact (g A).mpr ny ⟨u,(eitherSide B W d A x u w).elim id (fun t => False.elim (n t))⟩
theorem failed (e : equivR E) (d : inductionR (below W)) (a : enough B)
    (s : ∀ x y, T x → T y → E x y → x ≠ y → separate B W x y)
    (rc : FutureRec.RC (D (D Prop))) (h : ¬doable E T) :
    ¬doable coex (rangeP E (bottomPart W B E T) (negligible B W)) := by
  intro k
  apply TwinFields.transfer E T e _ h (bottomHits W B E T d e)
  apply transfer E _ _ e rc _ k
  intro x y b c m z
  em_cases p : x = y
  · exact p
  · exact False.elim ((different E T B W e d a s x y b c m p).2 z)
theorem opposedFamily (e : equivR E) (d : inductionR (below W)) (a : enough B)
    (s : ∀ x y, T x → T y → E x y → x ≠ y → separate B W x y)
    (P : D (D (D Prop))) (t : rangeP E (bottomPart W B E T) (negligible B W) P)
    (I J : D (D Prop)) (u : P I) (v : P J) (k : ¬coex I J) : incompatible I J := by
  obtain ⟨x,_,rfl⟩ := t
  obtain ⟨y,b,m,i⟩ := u
  obtain ⟨z,c,n,j⟩ := v
  have q : y ≠ z := by
    intro h
    subst z
    exact k (fun _ => (i _).trans (j _).symm)
  obtain ⟨A,l,f⟩ := (different E T B W e d a s y z b c
    (e.2.2 _ _ _ (e.2.1 _ _ m) n) q).1
  exact ⟨A,(i _).mpr l,(j _).mpr f⟩

#classicism_check refl same unique transfer different failed opposedFamily
#classicism_types refl same unique transfer different failed opposedFamily
end Classicism.ClassProfiles
