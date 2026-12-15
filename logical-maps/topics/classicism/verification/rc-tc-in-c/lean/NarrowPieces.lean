import GuardSize
namespace Classicism.NarrowPieces
open FutureRec Blocks Switches LexOrder MaskTest Heights Reaching
open GateWords PersistentChain CoverLift FailedCell OrderedCovers GuardSize
open OpenClass
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (J : D ι) (V : ι → D σ)
def piece (x : σ) := ∃ i, J i ∧ V i x
def query (x : σ) (i : ι) (p : Prop) := ∃ y, V i y ∧ E x y ∧ p = E x y
def ones (_ : σ) (p : Prop) := p = True
theorem functional (e : equivR E) (s : ∀ i, J i → single E (V i)) (x : σ) :
    graph J (query E V x) := by
  constructor
  · rintro i p q t ⟨y,a,b,rfl⟩ ⟨z,d,g,rfl⟩
    rw [s i t y z a d (e.2.2 _ _ _ (e.2.1 _ _ b) g)]
  · rintro i p _ ⟨y,_,b,rfl⟩
    exact b
theorem anchor (e : equivR E) (s : ∀ i, J i → single E (V i))
    (k : narrow J) (x : σ) (a : piece J V x) : stuck E (piece J V) ones x := by
  obtain ⟨p,u,d⟩ := k _ (functional E J V e s x)
  refine ⟨a,p,u,?_⟩
  rintro y q ⟨i,b,f⟩ r _ _
  have z := d i _ b ⟨y,f,r,rfl⟩
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show
    (p → E x y) → ¬(p ∧ q ∧ ¬E x y) from fun t j => j.2.2 (t j.1))) z)
variable (B : D Prop) (W : Prop → D Prop)
theorem goodPieces (e : equivR E) (s : ∀ i, J i → single E (V i))
    (k : narrow J) (rc : RC σ) (b : Protected.basis B W) :
    good E (piece J V) := by
  obtain ⟨U,v,l,m⟩ := goodStuck E (piece J V) ones B W e
    (fun _ => ⟨True,rfl,trivial⟩) rc b
  exact ⟨U,v,fun x t => (l x t).1,fun x t => m x (anchor E J V e s k x t)⟩
variable (T : D σ) (U : ι → D σ)
def pick (K : D (D σ) → D (D σ)) (i : ι) (x : σ) :=
  ∃ Y, K (supports E (U i)) Y ∧ Y x
theorem partialRow (K : D (D σ) → D (D σ)) (s : Selector K)
    (i : ι) (d : doable E (U i)) : supports E (U i) (pick E U K i) := by
  obtain ⟨Y,v,h,f⟩ := s _ d
  constructor
  · rintro x y ⟨X,a,l⟩ ⟨Z,b,t⟩
    rw [f X a] at l
    rw [f Z b] at t
    exact v.1 x y l t
  · intro x d
    obtain ⟨y,l,m⟩ := v.2 x d
    exact ⟨y,⟨Y,h,l⟩,m⟩
theorem combine (e : equivR E) (k : narrow J) (rc : RC σ) (b : Protected.basis B W)
    (m : RC (D σ)) (l : OrderedCovers.covers J T U) (h : ∀ i, J i → doable E (U i)) :
    doable E T := by
  obtain ⟨K,s⟩ := hasSelector m
  have f := fun i a => partialRow E U K s i (h i a)
  obtain ⟨Y,y,_,d⟩ := goodPieces E J _ B W e (fun i a => (f i a).1) k rc b
  refine ⟨Y,y,?_⟩
  intro x u
  obtain ⟨i,a,t⟩ := l x u
  obtain ⟨z,c,w⟩ := (f i a).2 x t
  obtain ⟨v,j,q⟩ := d z ⟨i,a,c⟩
  exact ⟨v,j,e.2.2 _ _ _ q w⟩
theorem cell (e : equivR E) (k : narrow J) (rc : RC σ) (b : Protected.basis B W)
    (m : RC (D σ)) (l : OrderedCovers.covers J T U) (h : ¬doable E T) :
    ∃ i, J i ∧ ¬doable E (U i) := by
  em_cases v : ∃ i, J i ∧ ¬doable E (U i)
  · exact v
  · apply False.elim
    apply h
    apply combine E J B W T U e k rc b m l
    intro i a
    em_cases j : doable E (U i)
    · exact j
    · exact False.elim (v ⟨i,a,j⟩)

#classicism_check functional anchor goodPieces partialRow combine cell
#classicism_types functional anchor goodPieces partialRow combine cell
end Classicism.NarrowPieces
