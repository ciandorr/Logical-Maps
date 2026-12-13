import Thinning
import FragmentLabels
namespace Classicism.ProfileLabels
open FutureRec Blocks MaskTest LexOrder PersistentChain CurrentRec CoverLift Thinning
open ProfileCell FragmentLabels GuardSize
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (T : D σ) (A : D ι) (q : ι → D ι)
    (B : D Prop) (J : D σ)
abbrev PairT (σ : Type) := Prop → D σ
def pair (p : Prop) (i : σ) (q : Prop) (j : σ) := p = q ∧ i = j
def bits (b : PairT σ) := ∃ p i, B p ∧ p ∧ J i ∧ pair p i = b
def code (U b : PairT σ) := ∃ p i, U p i ∧ pair p i = b
theorem atPair (U : PairT σ) (p : Prop) (i : σ) : code U (pair p i) ↔ U p i := by
  constructor
  · rintro ⟨q,j,a,h⟩
    have b : q = p ∧ j = i := by
      change pair q j p i
      rw [h]
      exact ⟨rfl,rfl⟩
    exact b.2 ▸ (b.1 ▸ a)
  · exact fun a => ⟨p,i,a,rfl⟩
variable (K : D (MapL σ σ) → D (MapL σ σ))
def tests (x : σ) := code (label J E T K x)
theorem thinCell (e : equivR E) (b : enough B)
    (h : localSize B J E T) (s : Selector K) (P : D (PairT σ)) :
    doable E (cell T (bits B J) (tests E T J K) P) := by
  refine ⟨_,?_,fun x d => ⟨x,d,e.1 x⟩⟩
  intro x y u v r
  apply distinct B J E T K h s e x y u.1 v.1 r
  intro t d
  obtain ⟨p,c,f,l⟩ := b t d
  obtain ⟨i,j,m,_⟩ := coded B J E T K h s x u.1 p c f
  have z : bits B J (pair p i) := ⟨p,i,c,f,j,rfl⟩
  refine ⟨p,c,f,l,i,m,?_⟩
  apply (atPair _ p i).mp
  exact (v.2 _ z).mp ((u.2 _ z).mpr ((atPair _ p i).mpr m))
theorem localCover (e : equivR E) (b : enough B)
    (h : localSize B J E T) (w : tooLong E T A q) (o : wo A q)
    (r : RC (D σ)) (k : RC σ) (c : RC (MapL σ σ))
    (a : hasSections A q (bits B J)) (l : RC (D (History ι (PairT σ)))) :
    doable E T := by
  em_cases d : doable E T
  · exact d
  · obtain ⟨L,s⟩ := hasSelector c
    obtain ⟨P,n⟩ := concentrate E T A q (bits B J) (tests E T J L) e r o d w a l k
    exact False.elim (n (thinCell E T B J L e b h s P))

def block (x z : σ) := T z ∧ E x z
def fits (x y : σ) := ∃ L, index (block E T y) (block E T x) L
theorem restrictLength (w : tooLong E T A q) (X : D σ) (d : inside T X) :
    tooLong E X A q := by
  rintro ⟨H,a,h⟩
  apply w
  refine ⟨H,?_,h⟩
  intro i u
  obtain ⟨x,b,f,m⟩ := a i u
  exact ⟨x,b,d x f,m⟩
theorem bySizes (e : equivR E) (b : enough B)
    (w : tooLong E T A q) (o : wo A q)
    (r : RC (D σ)) (k : RC σ) (c : RC (MapL σ σ))
    (l : RC (D (History ι (PairT σ))))
    (a : ∀ y, T y → hasSections A q (bits B (block E T y)))
    (p : hasLeast T (fits E T)) : doable E T := by
  em_cases m : doable E T
  · exact m
  · obtain ⟨X,h,n,f⟩ := minimumLevel E T A q (fits E T) o e r k m w p
    have v : ∃ y, X y := by
      em_cases g : ∃ y, X y
      · exact g
      · exact False.elim (n ⟨fun _ => False,fun _ _ t => False.elim t,
          fun y u => False.elim (g ⟨y,u⟩)⟩)
    obtain ⟨y,j⟩ := v
    have t : size (block E T y) E X := by
      intro x u
      obtain ⟨L,z,g⟩ := f x y u j
      refine ⟨L,?_,?_⟩
      · intro b' d
        exact z b' ⟨h b' d.1,d.2⟩
      · intro v' u' i a' b'
        exact g v' u' i ⟨h v' a'.1,a'.2⟩ ⟨h u' b'.1,b'.2⟩
    exact False.elim (n (localCover E X A q B (block E T y) e b
      (localOfSize B _ E X e t) (restrictLength E T A q w X h) o r k c (a y (h y j)) l))

#classicism_check atPair thinCell localCover restrictLength bySizes
#classicism_types atPair thinCell localCover restrictLength bySizes
end Classicism.ProfileLabels
