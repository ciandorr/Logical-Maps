import TwinFields
namespace Classicism.FragmentLabels
open FutureRec MaskTest Protected PersistentChain CoverLift FailedCell
open LexOrder TwinFields Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ ι γ : Type} [Ty σ] [Ty ι] [Ty γ]
abbrev SeqL (ι : Type) := Prop → D ι
abbrev MapL (σ ι : Type) := σ → D ι
variable (B : D Prop) (J : D ι)
def values (X : SeqL ι) := ∀ p, B p → p →
  ∃ i, J i ∧ X p i ∧ ∀ j, X p j → i = j
def close (X Y : SeqL ι) := ∀ u : Prop, u →
  ∃ p, B p ∧ p ∧ later p u ∧ ∃ i, X p i ∧ Y p i
variable (A : D γ) (H : γ → D (SeqL ι))
def coloring :=
  (∀ X, values B J X → ∃ a, A a ∧ H a X) ∧
  ∀ a X Y, A a → values B J X → values B J Y → H a X → H a Y → close B X Y
def index (U : D σ) (L : MapL σ ι) :=
  (∀ x, U x → ∃ i, J i ∧ L x i ∧ ∀ j, L x j → i = j) ∧
  ∀ x y i, U x → U y → L x i → L y i → x = y
variable (E : σ → D σ) (T : D σ)
def localSize := ∀ x, T x → ∀ p, B p → p →
  ∃ L, index J (req E T p x) L
def size := ∀ x, T x → ∃ L, index J (fun z => T z ∧ E x z) L
theorem localOfSize (e : equivR E) (u : size J E T) : localSize B J E T := by
  intro x t p _ a
  obtain ⟨L,i,k⟩ := u x t
  have v : ∀ z, req E T p x z → T z ∧ E x z :=
    fun z b => ⟨b.1,implies E e p a x z b.2⟩
  exact ⟨L,fun z h => i z (v z h),fun y z j d f => k y z j (v y d) (v z f)⟩
variable (K : D (MapL σ ι) → D (MapL σ ι))
def label (x : σ) (p : Prop) (i : ι) :=
  ∃ L, K (index J (req E T p x)) L ∧ L x i
theorem chosen (h : localSize B J E T) (s : Selector K) (x : σ) (d : T x)
    (p : Prop) (b : B p) (a : p) :
    ∃ L, index J (req E T p x) L ∧ ∀ z, req E T p x z →
      ∀ i, label J E T K z p i ↔ L z i := by
  obtain ⟨L,r,t,v⟩ := s _ (h x d p b a)
  refine ⟨L,r,?_⟩
  intro z j i
  unfold label
  rw [← congrReq E T p x z j.2]
  constructor
  · rintro ⟨P,w,m⟩
    rw [← v P w]
    exact m
  · exact fun m => ⟨L,t,m⟩
theorem coded (h : localSize B J E T) (s : Selector K) (x : σ) (d : T x) :
    values B J (label J E T K x) := by
  intro p b a
  have v : req E T p x x := ⟨d,self E p x⟩
  obtain ⟨L,i,r⟩ := chosen B J E T K h s x d p b a
  obtain ⟨j,c,k,u⟩ := i.1 x v
  exact ⟨j,c,(r x v j).mpr k,fun l m => u l ((r x v l).mp m)⟩
theorem apartAt (h : localSize B J E T) (s : Selector K) (x y : σ)
    (d : T x) (t : T y) (p : Prop) (b : B p) (a : p) (f : fragment E p x y)
    (i : ι) (u : label J E T K x p i) (v : label J E T K y p i) : x = y := by
  have l : req E T p x x := ⟨d,self E p x⟩
  have m : req E T p x y := ⟨t,f⟩
  obtain ⟨L,k,r⟩ := chosen B J E T K h s x d p b a
  exact k.2 x y i l m ((r x l i).mp u) ((r y m i).mp v)
theorem distinct (h : localSize B J E T) (s : Selector K) (e : equivR E)
    (x y : σ) (d : T x) (t : T y) (r : E x y)
    (v : close B (label J E T K x) (label J E T K y)) : x = y := by
  obtain ⟨p,b,a,f,i,j,k⟩ := v _ (rowEq E e x y r)
  exact apartAt B J E T K h s x y d t p b a f i j k

theorem classes (h : localSize B J E T) (s : Selector K) (e : equivR E)
    (c : coloring B J A H) (a : γ) (l : A a) :
    single E (fun x => T x ∧ H a (label J E T K x)) := by
  intro x y u v r
  exact distinct B J E T K h s e x y u.1 v.1 r
    (c.2 a _ _ l (coded B J E T K h s x u.1) (coded B J E T K h s y v.1) u.2 v.2)
theorem covered (h : localSize B J E T) (e : equivR E) (rc : RC (MapL σ ι))
    (rp : RC (D σ)) (o : ordered A) (c : coloring B J A H) : doable E T := by
  obtain ⟨L,s⟩ := hasSelector rc
  apply combine E A T (fun a x => T x ∧ H a (label J E T L x)) e rp o
  · intro x v
    obtain ⟨a,b,k⟩ := c.1 _ (coded B J E T L h s x v)
    exact ⟨a,b,v,k⟩
  · intro a d
    exact ⟨_,classes B J A H E T L h s e c a d,fun x v => ⟨x,v,e.1 x⟩⟩
theorem transversal (h : size J E (fun _ => True)) (e : equivR E)
    (rc : RC (MapL σ ι)) (rp : RC (D σ)) (o : ordered A)
    (c : coloring B J A H) : TCFor E :=
  allDone _ e (covered B J A H E _ (localOfSize B J E _ e h) e rc rp o c)
def represents (P X : SeqL ι) :=
   ∀ p, B p → p → ∀ i, P p i ↔ X p i
theorem listColor (b : enough B) (U : γ → SeqL ι)
    (d : ∀ X, values B J X → ∃ a, A a ∧ represents B (U a) X) :
    coloring B J A (fun a X => represents B (U a) X) := by
  refine ⟨d,?_⟩
  intro a X Y _ u _ k t w v
  obtain ⟨p,z,r,l⟩ := b w v
  obtain ⟨i,_,j,_⟩ := u p z r
  exact ⟨p,z,r,l,i,j,(t p z r i).mp ((k p z r i).mpr j)⟩

#classicism_check localOfSize chosen coded apartAt distinct classes covered transversal listColor
#classicism_types localOfSize chosen coded apartAt distinct classes covered transversal listColor
end Classicism.FragmentLabels
