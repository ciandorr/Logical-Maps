import SettledField
import RankGrowth
namespace Classicism.MaximumHeight
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest CurrentHeight AtomicJoin JoinDomain
open CurrentRegular ReadRank RankGrowth
set_option linter.unusedSectionVars false
variable {α ι σ : Type} [Ty α] [Ty ι] [Ty σ]
variable (g p : Prop) (D : ι → Prop) (J : ι → Tree α → Prop)
def value (i : ι) (u : Prop) :=
  ∃ x, J i x ∧ u = (∀ y, J i y ↔ y = x)
def unique := ∀ i, D i → ∀ x, J i x → ∀ y, J i y ↔ y = x
theorem pin (w : boundedWO) (o : ordered D) (k : unique D J) (u : g) :
    ∃ p : Prop, p ∧ later p g ∧ works D J p := by
  have j : ∀ i b, D i → value J i b → b := by
    rintro i b d ⟨x,h,rfl⟩
    exact k i d x h
  have l : ∀ i b c, D i → value J i b → value J i c → b = c := by
    rintro i b c d ⟨x,h,rfl⟩ ⟨y,m,rfl⟩
    rw [(k i d x h y).mp m]
  obtain ⟨p,t,f,a⟩ := OrderGerms.hold _ _ w o _ j l u
  exact ⟨p,t,f,fun i d x m => a i _ d ⟨x,m,rfl⟩⟩
def maximum (α σ : Type) := ∀ p : Prop, p → later p g → ¬ Contract.longer g p α σ
variable (K : (σ → Prop) → (σ → Prop)) (E : σ → (σ → Prop))
theorem regular (w : boundedWO) (o : ordered D) (k : unique D J) (u : g)
    (d : existsAt D g) (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (m : maximum g α σ) : ¬actual g D J := by
  intro t
  obtain ⟨p,l,f,h⟩ := pin g D J w o k u
  exact m p l f (Contract.larger g p K E f l
    (chart g D J p f h t (smaller D g p f d)) a0 (GuardCompare.narrow f v))
theorem proper (w : boundedWO) (u : g)
    (a0 : ∃ x : σ, x = x) (v : BranchEnd.active g K E)
    (m : maximum g α σ) (x : Tree α) (b : ready g x)
    (F : Tree α → Tree α → Prop) (k : unique (segment g x) F) :
    ¬actual g (segment g x) F := by
  have z : ordered (segment g x) := by
    refine ⟨prior g,⟨fun y _ => strict g y,fun y a c _ _ _ => (forestLaws g).1 y a c⟩,
      ?_,BranchCore.wf _ _ ?_ (fun y _ => wellFounded g y)⟩
    · intro y a j l d
      exact ((forestLaws g).2.1 y a x j l).elim (fun e => False.elim (d e)) id
    · exact fun a y l t => (forestLaws g).1 y a x t l
  exact regular g _ F K E w z k u ⟨_,whole g x b⟩ a0 v m
theorem orderedH : ordered (ready (α := α) g) :=
  ⟨prior g,⟨fun y _ => strict g y,fun y a c _ _ _ => (forestLaws g).1 y a c⟩,
   CurrentHeight.chain g,BranchCore.wf _ _ (inheritCut g) (fun y _ => wellFounded g y)⟩
def holds (α : Type) := ∀ x : Tree α, ready g x → later p (ready g x)
theorem original (w : boundedWO) (u : g) :
    ∃ p : Prop, p ∧ later p g ∧ holds g p α := by
  let F := fun (x : Tree α) (v : Prop) => v = ready g x
  obtain ⟨b,h,l,a⟩ := OrderGerms.hold _ g w (orderedH g) F
    (fun _ _ k t => (Iff.of_eq t).mpr k) (fun _ _ _ _ s t => s.trans t.symm) u
  exact ⟨b,h,l,fun x m => a x _ m rfl⟩

def full (α : Type) := ∀ s : Prop, s → later s g → allHit g s α
def good (α : Type) := p ∧ holds g p α ∧ full g α
theorem narrows : later (good g p α) p := nec% (show good g p α → p from And.left)
theorem strong (l : later p g) : later (good g p α) g :=
  GateWords.link _ _ _ (narrows g p) l
theorem advances (l : later p g) (t : good g p α) (y : Tree (Tree α))
    (h : ready (good g p α) y) : later (good g p α) (ready (good g p α) y) := by
  let d := good g p α
  have s : later d g := strong g p l
  obtain ⟨x,e,rfl⟩ := t.2.2 _ t s y h
  have w : later d g → d → ready g x → ready d (readRank g d x) :=
    fun a b => ReadRank.initial g d x a b
  exact mpG (mpG (mpG (carry (nec% w)) (again s)) (trueThere d))
    (GateWords.link _ _ _ (narrows g p) (t.2.1 x e))
def stable (α : Type) := later g (steady g (ready (α := α) g))
theorem stableAt (l : later p g) : stable (good g p α) (Tree α) :=
  modal_K _ _ (nec% (show later p g → good g p α →
    steady (good g p α) (ready (α := Tree α) (good g p α)) from advances g p)) (bare l)
theorem obtainStable (w : boundedWO) (u : g) (a : full g α) :
    ∃ p : Prop, p ∧ later p g ∧ stable p (Tree α) := by
  obtain ⟨t,v,h,b⟩ := original (α := α) g w u
  exact ⟨_,And.intro v ⟨b,a⟩,strong g t h,stableAt g t h⟩
def field (x : Tree α) := g ∧ ready g x
theorem branchAt (s : steady g (ready (α := α) g)) : branch g (field (α := α) g) :=
  ⟨fun x t => ⟨t.1,t.2.1,both (trueThere g) (s x t.2)⟩,
    fun a b h v => ⟨h.1,inheritCut g a b h.2 v⟩,
    fun a b h k => CurrentHeight.chain g a b h.2 k.2⟩
theorem wholeBranch (s : stable g α) : □ (branch g (field (α := α) g)) := by
  have t : (g → steady g (ready (α := α) g)) → branch g (field (α := α) g) := by
    intro a
    em_cases h : g
    · exact branchAt g (a h)
    · exact ⟨fun _ v => False.elim (h v.1),fun _ _ v _ => False.elim (h v.1),
        fun _ _ v => False.elim (h v.1)⟩
  exact modal_K _ _ (nec% t) s

variable (x : Tree α)
theorem reflects (u : g) (d : member g x) (h : ready g (readRank g g x)) :
    ready g x := by
  let F := readRank (α := α) g g
  have m : later g (GuardCompare.mono (segment g x) F) := by
    have l : g → GuardCompare.mono (segment g x) F := by
      intro a
      apply RankGrowth.inject g g _ (trueThere _) a
      intro s t v w k
      exact ((forestLaws g).2.1 s t x v w).elim (fun e => False.elim (k e)) id
    exact nec% l
  have l : GuardCompare.coversD (segment g x) F (segment g (F x)) :=
    fun y k => ReadRank.lift g g x y k
  have t := GuardCompare.pullWI _ _ _ m h.2 l (stay g x)
  have r : g → ∀ a, GuardCompare.inverse (segment g x) F (segment g (F x)) a ↔
      segment g x a :=
    fun a y => ⟨And.left,fun b => ⟨b,readEdge g g y x (trueThere _) a b⟩⟩
  exact ⟨d,wiReplace g _ _ u (nec% r) t⟩
theorem steadySmall (u : g) (h : stable g (Tree α)) :
    steady g (ready (α := α) g) := by
  intro y d
  have k := now u h (readRank g g y) (ReadRank.initial g g y (trueThere _) u d)
  exact mpG (mpG (mpG (carry (nec% (reflects g y))) (trueThere g))
    (carry (BranchCore.keepMember g y d.1))) k
theorem shrinkBase (h : stable g (Tree α)) : stable g α :=
  mpG (mpG (carry (nec% (steadySmall (α := α) g))) (trueThere g)) (again h)
theorem atBase (w : boundedWO) (u : g) (a : full g α) :
    ∃ p : Prop, p ∧ later p g ∧ stable p α := by
  obtain ⟨p,k,m,t⟩ := obtainStable g w u a
  exact ⟨p,k,m,shrinkBase p t⟩
theorem attained (w : boundedWO) (u : g) (a : full g (σ → Prop))
    (a0 : ∃ y : σ, y = y) (v : BranchEnd.active g K E) :
    ∃ p : Prop, p ∧ later p g ∧ stable p (σ → Prop) ∧ ∃ y : Tree (σ → Prop),
      (fun x => prior p x y) = field p := by
  obtain ⟨p,k,m,t⟩ := atBase g w u a
  exact ⟨p,k,m,t,_,BranchEnd.cutId p K E _ a0 (wholeBranch p t) (GuardCompare.narrow m v)⟩

#classicism_check pin regular proper orderedH original narrows strong advances stableAt obtainStable branchAt wholeBranch reflects steadySmall shrinkBase atBase attained
#classicism_types pin regular proper orderedH original narrows strong advances stableAt obtainStable branchAt wholeBranch reflects steadySmall shrinkBase atBase attained
end Classicism.MaximumHeight
