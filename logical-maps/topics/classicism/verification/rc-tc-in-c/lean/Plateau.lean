import Sweep
namespace Classicism.Plateau
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open QuotientBlocks Latent OpenCone Heights Sweep
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (A : D ι) (q : ι → D ι) (J : D β) (V : β → D ι)
def lower := ∀ m i j, J m → A i → A j → q i j → V m j → V m i
def unchanging (b : ι) := A b ∧ ∀ m, J m → V m b → ∀ i, A i → V m i
theorem threshold (s : RC ι) (l : limits A q J) (d : lower A q J V) :
    ∃ b, unchanging A J V b := by
  obtain ⟨K,k⟩ := hasSelector s
  let D' := fun m i => A i ∧ ¬V m i
  let F := fun m i => D' m i ∧ K (D' m) i
  have z : ∀ m, J m → ∀ i j, F m i → F m j → i = j := by
    intro m _ i j a b
    obtain ⟨_,_,_,h⟩ := k _ ⟨i,a.1⟩
    exact (h i a.2).trans (h j b.2).symm
  obtain ⟨b,u,h⟩ := l F z
  refine ⟨b,u,?_⟩
  intro m t a i v
  em_cases w : V m i
  · exact w
  · obtain ⟨j,f,c,_⟩ := k (D' m) ⟨i,v,w⟩
    exact False.elim (f.2 (d m j b t f.1 u (h m j t f.1 ⟨f,c⟩) a))
variable (E : σ → D σ) (T : D σ) (g : Prop) (K : D σ → D σ)
variable (P : D σ → D σ)
def presentAt (M : D σ) (i : ι) :=
  ∃ x, leftAt E T g K A q P i x ∧ P M x
theorem initialPart (o : OrderLaws q A) :
    lower A q (key σ g) (presentAt A q E T g K P) := by
  rintro M i j _ a b r ⟨x,v,t⟩
  exact ⟨x,shrinks E T g K A q P i j o a b r x v,t⟩
def shares (D' : D σ) (U : ι → D σ) :=
   ∀ x, D' x → ∀ M, key σ g M → P M x → ∀ i, A i → ∃ y, U i y ∧ P M y
theorem block (o : OrderLaws q A) (w : internalWF q A) (l : limits A q (key σ g))
    (s : RC ι) (k : Selector K) :
    ∃ b, A b ∧ shares A g P (leftAt E T g K A q P b) (levels E T g K A q P) := by
  obtain ⟨b,u,h⟩ := threshold A q _ _ s l (initialPart A q E T g K P o)
  refine ⟨b,u,?_⟩
  intro x t M v m i a
  obtain ⟨y,d,p⟩ := h M v ⟨x,t,m⟩ i a
  exact enter E T g K A q P i k (Sweep.works E T g K A q P o w) a M v y d p
def spread (D' : D σ) (U : ι → D σ) :=
  (∀ x, D' x → T x) ∧ ¬doable E D' ∧
  (∀ i, A i → (∀ x, U i x → T x) ∧ doable E (U i)) ∧
  (∀ i j, A i → A j → q i j → ∀ x y, U i x → U j y → ¬E x y) ∧
  (∀ i j, A i → A j → equalPos A q i j → ∀ x, U i x → U j x) ∧
  shares A g P D' U
theorem repeatAll (o : OrderLaws q A) (w : internalWF q A) (d : initial A q)
    (l : limits A q (key σ g)) (s : RC ι) (v : RC σ) (z : RC (D σ))
    (e : equivR E) (b : restricted (pairKey σ g)) (n : ¬doable E T) (t : g) :
    ∃ D' U, spread A q E T g P D' U := by
  obtain ⟨L,k⟩ := hasSelector v
  obtain ⟨a,u,h⟩ := block A q E T g L P o w l s k
  have f := Sweep.works E T g L A q P o w
  exact ⟨_,_,fun _ j => j.1,stillHard E T g L A q P a k f u e b d z n t,
    fun i j => ⟨fun x m => (fresh E T g L A q P i f j x m).1,
      usable E T g L A q P i k f j e b⟩,
    fun i j => different E T g L A q P i j f,
    fun i j => transport E T g L A q P i j f,h⟩

#classicism_check threshold initialPart block repeatAll
#classicism_types threshold initialPart block repeatAll
end Classicism.Plateau
