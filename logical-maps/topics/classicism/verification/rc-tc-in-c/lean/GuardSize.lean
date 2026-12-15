import PositiveType
namespace Classicism.GuardSize
open FutureRec Blocks Switches LexOrder MaskTest Heights Reaching
open GateWords PersistentChain CoverLift FailedCell
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (J : D ι) (F : ι → D Prop)
def graph :=
  (∀ i p q, J i → F i p → F i q → p = q) ∧ ∀ i p, J i → F i p → p
def bounds (r : Prop) := ∀ i p, J i → F i p → later r p
def narrow := ∀ F, graph J F → ∃ r : Prop, r ∧ bounds J F r
theorem fromOrder (w : boundedWO) (o : ordered J) : narrow J :=
  fun G k => boundGraph J w o G k.1 k.2
theorem bothTrue {p q : Prop} (a : p) (b : q) : p ∧ q := ⟨a,b⟩
theorem leftMeet (p q : Prop) : later (p ∧ q) p :=
  nec% (show p ∧ q → p from And.left)
theorem rightMeet (p q : Prop) : later (p ∧ q) q :=
  nec% (show p ∧ q → q from And.right)
def enough (A : D Prop) := ∀ p : Prop, p → ∃ q : Prop, A q ∧ q ∧ later q p
def misses (A : D Prop) (p : Prop) := p ∧ ∀ q, A q → q → ¬later q p
theorem failure (A : D Prop) (h : ¬enough A) : ∃ p, misses A p := by
  em_cases z : ∃ p, misses A p
  · exact z
  · apply False.elim
    apply h
    intro p t
    em_cases d : ∃ q : Prop, A q ∧ q ∧ later q p
    · exact d
    · exact False.elim (z ⟨p,t,fun q a b c => d ⟨q,a,b,c⟩⟩)
def take (K : D Prop → D Prop) (F : ι → D Prop) (i : ι) (p : Prop) :=
  F i p ∧ K (F i) p
theorem choose (z : RC Prop) (a : narrow J) (v : ∀ i, J i → ∃ p : Prop, F i p ∧ p) :
    ∃ r : Prop, r ∧ ∀ i, J i → ∃ p, F i p ∧ p ∧ later r p := by
  obtain ⟨K,s⟩ := hasSelector z
  let L := fun (i : ι) (p : Prop) => F i p ∧ p
  have h : graph J (take K L) := by
    refine ⟨?_,fun _ _ _ b => b.1.2⟩
    intro i p q d b c
    obtain ⟨_,_,_,l⟩ := s (L i) (v i d)
    exact (l p b.2).trans (l q c.2).symm
  obtain ⟨r,t,k⟩ := a _ h
  refine ⟨r,t,?_⟩
  intro i b
  obtain ⟨p,u,e,_⟩ := s (L i) (v i b)
  exact ⟨p,u.1,u.2,k i p b ⟨u,e⟩⟩
variable (A : D Prop) (U : ι → D Prop)
theorem restrictTo (a : enough A) (g : Prop) (b : g) :
    enough (fun p => A p ∧ later p g) := by
  intro t u
  obtain ⟨q,j,v,d⟩ := a _ (bothTrue u b)
  exact ⟨q,⟨j,link _ _ _ d (rightMeet _ _)⟩,v,link _ _ _ d (leftMeet _ _)⟩
theorem cell (z : RC Prop) (k : narrow J) (a : enough A)
    (c : ∀ q, A q → q → ∃ i, J i ∧ U i q) :
    ∃ i, J i ∧ enough (fun q => A q ∧ U i q) := by
  em_cases h : ∃ i, J i ∧ enough (fun q => A q ∧ U i q)
  · exact h
  · have f : ∀ i, J i → ∃ p : Prop, misses (fun q => A q ∧ U i q) p ∧ p := by
      intro i t
      obtain ⟨p,b⟩ := failure _ (fun e => h ⟨i,t,e⟩)
      exact ⟨p,b,b.1⟩
    obtain ⟨r,t,b⟩ := choose J _ z k f
    obtain ⟨q,d,u,m⟩ := a r t
    obtain ⟨i,j,l⟩ := c q d u
    obtain ⟨p,v,_,e⟩ := b i j
    exact False.elim (v.2 q ⟨d,l⟩ u (link _ _ _ m e))
theorem dichotomy (B : D Prop) (a : enough A) :
    enough (fun q => A q ∧ B q) ∨ enough (fun q => A q ∧ ¬B q) := by
  em_cases h : enough (fun q => A q ∧ B q)
  · exact Or.inl h
  · obtain ⟨p,t,u⟩ := failure _ h
    apply Or.inr
    intro q v
    obtain ⟨w,d,b,m⟩ := a _ (bothTrue v t)
    exact ⟨w,⟨d,fun e => u w ⟨d,e⟩ b (link _ _ _ m (rightMeet _ _))⟩,b,
      link _ _ _ m (leftMeet _ _)⟩
theorem forcedNew (v : graph J F) (h : ¬∃ p : Prop, p ∧ bounds J F p)
    (p : Prop) (s : p) : ∃ i q, J i ∧ F i q ∧ q ∧ ¬later p q := by
  em_cases d : ∃ i q, J i ∧ F i q ∧ q ∧ ¬later p q
  · exact d
  · apply False.elim
    apply h
    refine ⟨p,s,?_⟩
    intro i q a k
    em_cases b : later p q
    · exact b
    · exact False.elim (d ⟨i,q,a,k,v.2 i q a k,b⟩)

variable (T : D σ) (V : ι → D σ)
theorem union (z : RC Prop) (b : narrow J) (l : OrderedCovers.covers J T V)
    (n : ∀ i, J i → narrow (V i)) : narrow T := by
  intro G k
  let B := fun (i : ι) p => ∀ x q, V i x → T x → G x q → later p q
  have f : ∀ i, J i → ∃ p : Prop, B i p ∧ p := by
    intro i a
    obtain ⟨p,u,d⟩ := n i a (fun x q => T x ∧ G x q)
      ⟨fun x _ _ _ h m => k.1 x _ _ h.1 h.2 m.2,fun x _ _ h => k.2 x _ h.1 h.2⟩
    exact ⟨p,fun x q c t e => d x q c ⟨t,e⟩,u⟩
  obtain ⟨r,u,h⟩ := choose J B z b f
  refine ⟨r,u,?_⟩
  intro x q t m
  obtain ⟨i,a,y⟩ := l x t
  obtain ⟨p,d,_,c⟩ := h i a
  exact link _ _ _ c (d x q y t m)
theorem double (z : RC Prop) (b : narrow J) (n : narrow T) (P : ι → D σ) :
    ∃ r : Prop, r ∧ ∀ i x, J i → T x → P i x → later r (P i x) := by
  let B := fun i r => ∀ x, T x → P i x → later r (P i x)
  have f : ∀ i, J i → ∃ p : Prop, B i p ∧ p := by
    intro i _
    obtain ⟨p,u,d⟩ := n (fun x q => P i x ∧ q = P i x)
      ⟨fun _ _ _ _ h m => h.2.trans m.2.symm,fun _ _ _ h => (Iff.of_eq h.2).mpr h.1⟩
    exact ⟨p,fun x t e => d x _ t ⟨e,rfl⟩,u⟩
  obtain ⟨r,u,h⟩ := choose J B z b f
  refine ⟨r,u,?_⟩
  intro i x a t m
  obtain ⟨p,d,_,c⟩ := h i a
  exact link _ _ _ c (d x t m)
variable (E : σ → D σ) (L : ι → D σ)
theorem common (z : RC Prop) (b : narrow J) :
    ∃ p : Prop, p ∧ ClassLabels.protectedAt E J L p := by
  obtain ⟨p,t,d⟩ := double J J z b b (fun i j => coex (L i) (L j))
  exact ⟨p,t,fun _ i j h k => d i j h.1 k.1 (fun x => (h.2 x).trans (k.2 x).symm)⟩
theorem covered (z : RC Prop) (b : narrow J) (rc : RC σ) (e : equivR E)
    (v : ∀ x, T x → ClassLabels.coversClass E J L x) : doable E T := by
  obtain ⟨p,t,d⟩ := common J E L z b
  obtain ⟨K,s⟩ := hasSelector rc
  refine ⟨ClassLabels.picked E K J L p,ClassLabels.canonical E K J L p e s t d,?_⟩
  intro x a
  obtain ⟨y,c,u⟩ := ClassLabels.represented E K J L p e s t x (v x a)
  exact ⟨y,u,e.2.1 _ _ c⟩
theorem handles (z : RC Prop) (b : narrow T) (rc : RC σ) (e : equivR E) :
    doable E T :=
  covered T T E E z b rc e (fun x a => ⟨x,a,fun _ => Iff.rfl⟩)

#classicism_check fromOrder bothTrue leftMeet rightMeet failure choose restrictTo cell dichotomy forcedNew union double common covered handles
#classicism_types fromOrder bothTrue leftMeet rightMeet failure choose restrictTo cell dichotomy forcedNew union double common covered handles
end Classicism.GuardSize
