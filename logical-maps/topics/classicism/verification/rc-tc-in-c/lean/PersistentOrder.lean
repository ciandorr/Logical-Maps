import OrderGerms
namespace Classicism.PersistentOrder
open FutureRec Blocks Switches LexOrder MaskTest OutputBlocks
open Reaching OpenCone Heights Forest Bisim ExtendGuard
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D ι) (r : ι → D ι) (g p : Prop)
def goodRow (i : ι) (p : Prop) := p ∧ ∀ j, A j → r i j → later p (r i j)
theorem rowCan (w : boundedWO) (o : ordered A) (i : ι) : ∃ p, goodRow A r i p := by
  obtain ⟨p,u,k⟩ := boundGraph A w o (fun j t => t = r i j ∧ t)
    (fun _ _ _ _ a b => a.1.trans b.1.symm) (fun _ _ _ a => a.2)
  exact ⟨p,u,fun j t h => k j _ t ⟨rfl,h⟩⟩
def lasts := ∀ i j, A i → A j → r i j → later p (r i j)
theorem pin (w : boundedWO) (o : ordered A) (z : RC Prop) :
    ∃ p : Prop, p ∧ lasts A r p := by
  obtain ⟨K,s⟩ := hasSelector z
  let F := fun i b => goodRow A r i b ∧ K (goodRow A r i) b
  have v : ∀ i x y, A i → F i x → F i y → x = y := by
    intro i x y _ a b
    obtain ⟨_,_,_,k⟩ := s _ (rowCan A r w o i)
    exact (k x a.2).trans (k y b.2).symm
  obtain ⟨p,u,h⟩ := boundGraph A w o F v (fun _ _ _ a => a.1.1)
  refine ⟨p,u,?_⟩
  intro i j a b d
  obtain ⟨q,k,l,_⟩ := s _ (rowCan A r w o i)
  exact GateWords.link _ _ _ (h i q a ⟨k,l⟩) (k.2 j b d)
def reliable := wo A r ∧ steady p A ∧ lasts A r p ∧ ∀ i, A i → reached r p i
theorem allAtOnce (w : boundedWO) (o : wo A r) (z : RC Prop) (u : g) :
    ∃ p : Prop, p ∧ later p g ∧ reliable A r p := by
  obtain ⟨q,v,h⟩ := realize A r w o z
  obtain ⟨t,d,k⟩ := pin A r w ⟨r,o⟩ z
  obtain ⟨b,l,f⟩ := boundGraph A w ⟨r,o⟩ (fun i a => a = A i)
    (fun _ _ _ _ x y => x.trans y.symm) (fun _ _ m y => (Iff.of_eq y).mpr m)
  let c := g ∧ q ∧ t ∧ b
  have a : later c q := nec% (show c → q from fun m => m.2.1)
  have j : later c t := nec% (show c → t from fun m => m.2.2.1)
  have s : later c b := nec% (show c → b from fun m => m.2.2.2)
  exact ⟨c,⟨u,v,d,l⟩,nec% (show c → g from And.left),o,
    fun i y => GateWords.link _ _ _ s (f i _ y rfl),
    fun i m y x v => GateWords.link _ _ _ j (k i m y x v),fun i y => keep r q c i a (h i y)⟩
def subfield (i : ι) := g ∧ A i
def edges (i j : ι) := g ∧ A i ∧ A j ∧ r i j
def passes := p ∧ reliable A r p
theorem below : later (passes A r p) p := nec% (show passes A r p → p from And.left)
theorem forward (i : ι) (v : subfield A (passes A r p) i) :
    later (passes A r p) (subfield A (passes A r p) i) :=
  both (trueThere _) (GateWords.link _ _ _ (below A r p) (v.1.2.2.1 i v.2))
theorem laws : Forest.laws (passes A r p) (edges A r (passes A r p)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j k ⟨a,b,c,d⟩ ⟨_,_,f,h⟩
    exact ⟨a,b,f,a.2.1.1.2 _ _ _ b c f d h⟩
  · rintro i j k ⟨a,b,e,d⟩ ⟨_,c,_,f⟩
    em_cases v : i = j
    · exact Or.inl v
    · exact Or.inr ((a.2.1.2.1 i j b c v).imp (fun t => ⟨a,b,c,t⟩) (fun t => ⟨a,c,b,t⟩))
  · rintro i j ⟨a,b,c,d⟩
    have w := below A r p
    exact ⟨a,both (trueThere _) (both (GateWords.link _ _ _ w (a.2.2.1 i b))
      (both (GateWords.link _ _ _ w (a.2.2.1 j c))
        (GateWords.link _ _ _ w (a.2.2.2.1 i j b c d))))⟩
  · rintro i j ⟨a,b,_,_⟩
    apply ExtendGuard.mono (ExtendGuard.dep r p)
    · exact nec% (show inc (ExtendGuard.dep r p) (edges A r (passes A r p))
        from fun _ _ v => ⟨v.1.1,v.2.2.2⟩)
    · exact a.2.2.2.2 i b
theorem field : BranchEnd.field (passes A r p) (edges A r (passes A r p))
    (subfield A (passes A r p)) := by
  refine ⟨fun i v => ⟨v.1,forward A r p i v⟩,?_⟩
  rintro i j ⟨a,b⟩ ⟨_,c⟩ h
  exact (a.2.1.2.1 _ _ b c h).imp (fun t => ⟨a,b,c,t⟩) (fun t => ⟨a,c,b,t⟩)

abbrev edgeSet := edges A r (passes A r p)
abbrev domain := subfield A (passes A r p)
theorem allReached (x : ι) : accessible (edgeSet A r p) x := by
  apply accProgress
  exact nec% (show ∀ y, edgeSet A r p y x → accessible (edgeSet A r p) y from
    fun y h => (laws A r p).2.2.2 y x h)
theorem induct : inductionOn (edgeSet A r p) :=
  fun P f x => accAt _ P f x (allReached A r p x)
open BranchEnd
variable (K : D σ → D σ) (E : σ → D σ)
abbrev rows := lab (edgeSet A r p) (domain A r p) K E
abbrev relation := target (edgeSet A r p) (domain A r p) (rows A r p K E)
def pos (x : ι) := rank (passes A r p) (relation A r p K E)
  (Compression.mask (domain A r p) (rows A r p K E) x)
def endNode := rank (passes A r p) (relation A r p K E) (BranchEnd.full (σ := σ))
theorem admitted (a0 : ∃ x : σ, x = x) (v : BranchEnd.active (passes A r p) K E) :
    legal (passes A r p) (relation A r p K E) := by
  obtain ⟨x,_⟩ := a0
  have t := modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab (passes A r p) (edgeSet A r p) (domain A r p) K E))
      (nec% (show ∃ x : σ, x = x from ⟨x,rfl⟩)))
    (nec% (nec% (induct A r p)))) (nec% (field A r p))) (bare v)
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget (passes A r p) (edgeSet A r p) (domain A r p) (rows A r p K E)))
    (modal_four _ t)) (nec% (allReached A r p))) (nec% (field A r p))) (nec% (laws A r p))
def depicts (t : Tree (D σ)) (F : ι → Tree (D σ)) :=
  (∀ y, prior g y t ↔ ∃ x, A x ∧ F x = y) ∧
    ∀ a b, A a → A b → r a b → prior g (F a) (F b)
theorem atPass (u : passes A r p) (l : legal (passes A r p) (relation A r p K E)) :
    depicts A r (passes A r p) (endNode A r p K E) (pos A r p K E) := by
  constructor
  · intro y
    constructor
    · intro h
      obtain ⟨z,k,rfl⟩ := liftRank _ _ _ _ h
      obtain ⟨x,a,rfl⟩ := (preTop _ _ _ z).mp k
      exact ⟨x,a.2,rfl⟩
    · rintro ⟨x,a,rfl⟩
      exact rankLt _ _ _ _ l (toTop _ _ _ x ⟨u,a⟩)
  · intro i j a b h
    exact rankLt _ _ _ _ l (toEdge _ _ _ i j ⟨u,a⟩ ⟨u,b⟩ ⟨u,a,b,h⟩)
theorem present (w : boundedWO) (o : wo A r) (z : RC Prop) (u : g)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E) :
    ∃ q : Prop, q ∧ later q g ∧ ∃ t : Tree (D σ), member q t ∧ ∃ F, depicts A r q t F := by
  obtain ⟨b,j,h,k⟩ := allAtOnce A r g w o z u
  have l := GateWords.link _ _ _ (below A r b) h
  have f := admitted A r b K E a0 (GuardCompare.narrow l v)
  exact ⟨_,⟨j,k⟩,l,_,isRank _ _ _,_,atPass A r b K E ⟨j,k⟩ f⟩

#classicism_check rowCan pin allAtOnce below forward laws field allReached induct admitted atPass present
#classicism_types rowCan pin allAtOnce below forward laws field allReached induct admitted atPass present
end Classicism.PersistentOrder
