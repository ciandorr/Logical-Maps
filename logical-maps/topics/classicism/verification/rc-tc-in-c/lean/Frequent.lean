import NarrowPieces
import FreshValue
namespace Classicism.Frequent
open FutureRec Blocks Switches LexOrder MaskTest Heights Reaching
open GateWords PersistentChain CoverLift FailedCell OrderedCovers GuardSize
open Support OutputBlocks Unavoidable
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (T : D σ) (B : D Prop) (K : D σ → D σ)
def limited := ∀ A, (∀ x, A x → T x) → ordered A → narrow A
def mask (X : D σ) (p : Prop) (x : σ) := p ∧ X x
def picks (X : D σ) (p : Prop) (x : σ) :=
  p ∧ X x ∧ K (mask X p) x
def freq (X : D σ) (x : σ) :=
  ∀ u : Prop, u → ∃ p : Prop, B p ∧ later p u ∧ picks K X p x
def seen (X : D σ) (x : σ) := ∃ p, B p ∧ picks K X p x
variable (X Y : D σ)
theorem same (p : Prop) (q : later p (coex X Y)) :
    mask X p = mask Y p := by
  apply intensionality
  exact modal_K _ _ (nec% (show (p → coex X Y) → coex (mask X p) (mask Y p) from
    fun t z => ⟨fun w => ⟨w.1,(t w.1 z).mp w.2⟩,
      fun w => ⟨w.1,(t w.1 z).mpr w.2⟩⟩)) q
theorem naturalFreq : natural T True (freq B K) := by
  intro X Y _ _ e x t d u a
  obtain ⟨p,b,r,v⟩ := d _ (bothTrue a e)
  have z := same X Y p (link _ _ _ r (rightMeet _ _))
  refine ⟨p,b,link _ _ _ r (leftMeet _ _),v.1,(e x).mp t,?_⟩
  rw [← z]
  exact v.2.2
theorem unique (s : Selector K) (p : Prop) (x y : σ) (a : picks K X p x)
    (b : picks K X p y) : x = y := by
  obtain ⟨_,_,_,d⟩ := s (mask X p) ⟨x,a.1,a.2.1⟩
  exact (d x a.2.2).trans (d y b.2.2).symm
theorem orderedSeen (s : Selector K) (o : ordered B) : ordered (seen B K X) := by
  apply orderRange B B _ (fun p _ x => picks K X p x) o o
  constructor
  · rintro x ⟨p,t,h⟩
    exact ⟨p,p,t,t,h⟩
  · exact fun p _ x y _ _ => unique K X s p x y
theorem orderedFreq (s : Selector K) (o : ordered B) : ordered (freq B K X) := by
  apply suborder _ (orderedSeen B K X s o)
  intro x h
  obtain ⟨p,b,_,t⟩ := h _ trivial
  exact ⟨p,b,t⟩
def absent (x : σ) (u : Prop) :=
  u ∧ ∀ p, B p → later p u → ¬picks K X p x
theorem disappears (x : σ) (d : ¬freq B K X x) : ∃ u, absent B K X x u ∧ u := by
  em_cases h : ∃ u, absent B K X x u ∧ u
  · exact h
  · apply False.elim
    apply d
    intro u v
    em_cases b : ∃ p, B p ∧ later p u ∧ picks K X p x
    · exact b
    · exact False.elim (h ⟨u,⟨v,fun p t r y => b ⟨p,t,r,y⟩⟩,v⟩)
theorem occurs (s : Selector K) (z : RC Prop) (l : enough B)
    (n : narrow (seen B K X)) (u : ∃ x, X x) : ∃ x, X x ∧ freq B K X x := by
  em_cases h : ∃ x, X x ∧ freq B K X x
  · exact h
  · apply False.elim
    have f : ∀ x, seen B K X x → ∃ u, absent B K X x u ∧ u := by
      rintro x ⟨_,_,d⟩
      exact disappears B K X x (fun v => h ⟨x,d.2.1,v⟩)
    obtain ⟨w,t,k⟩ := choose _ _ z n f
    obtain ⟨p,d,v,r⟩ := l w t
    obtain ⟨x,a⟩ := u
    obtain ⟨y,j,e,_⟩ := s (mask X p) ⟨x,v,a⟩
    have m : picks K X p y := ⟨v,j.2,e⟩
    obtain ⟨q,b,_,c⟩ := k y ⟨p,d,m⟩
    exact b.2 p d (link _ _ _ r c) m
theorem advancesFreq (s : Selector K) (z : RC Prop) (l : enough B) (o : ordered B)
    (n : limited T) : advances T True (freq B K) := by
  intro X w u
  apply occurs B K X s z l _ u
  apply n _ _ (orderedSeen B K X s o)
  rintro x ⟨p,_,m⟩
  exact (box_elim w x m.2.1).1

theorem long (n : limited T) (o : ordered B) (w : wide B) (rc : RC σ) :
    tooLong T B := by
  intro F d
  obtain ⟨S,h⟩ := hasSelector rc
  let L := fun (p : Prop) (x : σ) => T x ∧ F x p ∧ ∀ j, F x j → p = j
  let M := fun p x => L p x ∧ S (L p) x
  let V := fun x => ∃ p, B p ∧ M p x
  have v : ordered V := by
    apply orderRange B B _ (fun p _ x => M p x) o o
    constructor
    · rintro x ⟨p,t,f⟩
      exact ⟨p,p,t,t,f⟩
    · intro p _ x y t _ f j
      obtain ⟨_,_,_,b⟩ := h (L p) (d p t)
      exact (b x f.2).trans (b y j.2).symm
  have a : narrow V := n V (fun _ b => b.elim fun _ t => t.2.1.1) v
  have m : graph V (fun x p => B p ∧ M p x) :=
    ⟨fun _ _ _ _ y z => y.2.1.2.2 _ z.2.1.2.1,fun _ _ _ y => w.1 _ y.1⟩
  obtain ⟨q,t,k⟩ := a _ m
  apply w.2
  refine ⟨q,t,?_⟩
  intro p b
  obtain ⟨x,j,f,_⟩ := h (L p) (d p b)
  exact k x p ⟨p,b,j,f⟩ ⟨b,j,f⟩
variable (A : D ι) (r : ι → D ι)
theorem assemble (h : solved T True (freq B K) r A)
    (s : Selector K) (z : RC Prop) (l : enough B) (o : ordered B)
    (n : limited T) (d : tooLong T A) (u : wo A r) (m : RC (OrderedCovers.Rel σ)) :
    ordered T := by
  apply OrderedCovers.union A T (run T True (freq B K) r A) m ⟨r,u⟩ _
    (complete T _ _ A r trivial h (advancesFreq T B K s z l o n) u.2.1 d)
  intro i a
  apply suborder _ (orderedFreq B K (row T True (freq B K) r A i) s o)
  intro x k
  obtain ⟨_,Y,t,w,y⟩ := (h i a x).mp k
  exact naturalFreq T B K Y _ t (within T True _ _ _ i) w x
    ((w x).mpr ((h i a x).mp k).1) y
theorem wellOrder (rc : RC σ) (z : RC Prop) (m : RC (OrderedCovers.Rel σ))
    (l : enough B) (o : ordered B) (w : wide B) (n : limited T) : ordered T := by
  have d := long T B n o w rc
  obtain ⟨S,s⟩ := hasSelector rc
  obtain ⟨q,a⟩ := o
  exact assemble T B S B q (works T True (freq B S) q B a.1 a.2.2)
    s z l ⟨q,a⟩ n d a m
theorem ofNarrow (rc : RC σ) (z : RC Prop) (m : RC (OrderedCovers.Rel σ))
    (l : enough B) (o : ordered B) (w : wide B) (n : narrow T) : ordered T := by
  apply wellOrder T B rc z m l o w
  intro A k _ F f
  have q : graph T (fun x p => A x ∧ F x p) :=
    ⟨fun x p r _ i j => f.1 x p r i.1 i.2 j.2, fun x p _ i => f.2 x p i.1 i.2⟩
  obtain ⟨r,t,b⟩ := n _ q
  exact ⟨r,t,fun x p d v => b x p (k x d) ⟨d,v⟩⟩

#classicism_check same naturalFreq unique orderedSeen orderedFreq disappears occurs advancesFreq long assemble wellOrder ofNarrow
#classicism_types same naturalFreq unique orderedSeen orderedFreq disappears occurs advancesFreq long assemble wellOrder ofNarrow
end Classicism.Frequent
