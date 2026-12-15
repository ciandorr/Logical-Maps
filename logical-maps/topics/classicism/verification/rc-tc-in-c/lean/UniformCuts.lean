import TupleHeight
import CutSwitch
namespace Classicism.UniformCuts
open FutureRec Heights Forest BranchEnd Latent MaskTest CutSwitch MaskClosure
open OpenCone Bisim GateWords Switches
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g c : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (x t u v : N σ)
def signal := g ∧ t = x
def splice := graft g (signal g x t) K E u t
theorem stays : □ (keeps g (signal g x t)) :=
  nec% (show keeps g (signal g x t) from
    fun h => both (trueThere g) (carry (necessity_of_identity _ _ h.2)))
theorem gate (h : prior g u t) : □ (signal g x t → prior g u t) :=
  link _ _ _ (nec% (show signal g x t → g from And.left)) (priorPersistent g _ _ h).2
theorem original (a0 : ∃ a : σ, a = a) (l : active g K E) (n : t ≠ x)
    (h : prior g u t) : twins g u (splice g K E x t u) :=
  sameCut g _ K E u t a0 l (stays g x t) (fun z => n z.2) (gate g x t u h)
theorem sameThere (a0 : ∃ a : σ, a = a) (l : active g K E) (h : prior g u t)
    (b : later c g) (j : later c (t = x)) : later c (splice g K E x t u = x) := by
  have k := onCut g c _ K E u t a0 l (stays g x t) (priorMember g _ _ h).2
    (both b j) (gate g x t u h)
  exact mpG (mpG (carry (nec% (show splice g K E x t u = t → t = x →
    splice g K E x t u = x from Eq.trans))) k) j
theorem allCuts (a0 : ∃ a : σ, a = a) (l : active g K E) (h : prior g u t) :
    □ (∀ w, prior g w (splice g K E x t u) ↔ seam g (signal g x t) u t w) :=
  represents g K E _ a0 (allFits g _ u t (stays g x t) (gate g x t u h)) l
theorem inclusion (a0 : ∃ a : σ, a = a) (l : active g K E) (h : prior g u t)
    (k : prior g v t) (s : prior g u v) :
    □ (∀ w, prior g w (splice g K E x t u) → prior g w (splice g K E x t v)) := by
  let d := signal g x t
  let p := splice g K E x t u
  let r := splice g K E x t v
  have m : (∀ w, prior g w p ↔ seam g d u t w) → (∀ w, prior g w r ↔ seam g d v t w) →
      (g → prior g u v) → ∀ w, prior g w p → prior g w r := by
    intro a b j w i
    apply (b w).mpr
    rcases (a w).mp i with i|i
    · exact Or.inl ((forestLaws g).1 _ _ _ i (j (priorPersistent g _ _ i).1))
    · exact Or.inr i
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% m)
    (allCuts g K E x t u a0 l h)) (allCuts g K E x t v a0 l k)) (priorPersistent g _ _ s).2
theorem separate (a0 : ∃ a : σ, a = a) (l : active g K E) (n : t ≠ x)
    (h : prior g u t) (k : prior g v t) (s : prior g u v) :
    splice g K E x t u ≠ splice g K E x t v := by
  intro e
  have b := ((original g K E x t v a0 l n k).2 u).mpr s
  rw [← e] at b
  exact strict g u (((original g K E x t u a0 l n h).2 u).mp b)

variable (q : N σ → D (N σ)) (b a : N σ)
def atHeight (y : N σ) := member g y ∧ ∀ z, q y z ↔ q a z
def respects := ∀ u v : N σ, twins g u v → ∀ z, q u z ↔ q v z
theorem farther (o : transitive q) (s : positional (member g) q (prior g))
    (w : projects (member g) q g b) (m : tail (member g) q b x) (j : member g a)
    (f : ¬c) (l : later c g) : ∃ y, member g y ∧ y ≠ x ∧ q a y ∧ later c (y = x) := by
  obtain ⟨d,e,h,k⟩ : ∃ d, member g d ∧ ¬ q d a ∧ ¬ q d x := by
    em_cases r : q a x
    · exact ⟨x,m.1,fun v => s.1 x m.1 (o x a x v r),s.1 _ m.1⟩
    · exact ⟨a,j,s.1 a j,r⟩
  obtain ⟨i,o,v⟩ := s.2.1 d e
  obtain ⟨y,p,r,t⟩ := w x m c f l i o
  have h' := s.2.2.1 d i y e o p v r
  have le : ∀ u, member g u → ¬ q d u → q u y := by
    intro u n z
    em_cases f : q u y
    · exact f
    · exact False.elim (z (s.2.2.1 _ _ _ e p n h' f))
  exact ⟨y,p,fun u => s.1 x m.1 (u ▸ le x m.1 k),le a j h,t⟩
theorem fill (o : transitive q) (a0 : ∃ a : σ, a = a) (l : active g K E)
    (s : positional (member g) q (prior g)) (r : respects g q)
    (w : projects (member g) q g b) (m : tail (member g) q b x) (j : member g a) :
    contact g (atHeight g q a) x := by
  intro d f h
  obtain ⟨y,p,n,k,t⟩ := farther g d x q b a o s w m j f h
  obtain ⟨z,_,v,u⟩ := s.2.2.2 _ _ j p k
  have b' := original g K E x y z a0 l n v
  exact ⟨_,⟨b'.1,fun i => (r _ _ b' i).symm.trans (u i)⟩,sameThere g d K E x y z a0 l v h t⟩
theorem uniform (a0 : ∃ a : σ, a = a) (l : active g K E)
    (s : positional (member g) q (prior g)) (r : respects g q)
    (t : transitive q) (z : RC (N σ))
    (u : limits (member g) q (Sweep.key (N σ) g)) :
    ∃ d, member g d ∧ ∀ x, tail (member g) q d x →
      ∀ y, member g y → contact g (atHeight g q y) x := by
  obtain ⟨d,h,w⟩ := fromLimits (member g) q g t z u
  exact ⟨d,h,fun v m i j => fill g K E v q d i t a0 l s r w m j⟩

#classicism_check stays gate original sameThere allCuts inclusion separate farther fill uniform
#classicism_types stays gate original sameThere allCuts inclusion separate farther fill uniform
end Classicism.UniformCuts
