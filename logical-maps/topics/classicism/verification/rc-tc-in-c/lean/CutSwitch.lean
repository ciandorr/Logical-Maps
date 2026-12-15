import MaximumHeight
namespace Classicism.CutSwitch
open FutureRec Heights Forest BranchEnd Latent MaskTest HeightBasis
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev N (σ : Type) := Tree (σ → Prop)
variable (g c d : Prop) (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
variable (z t u x : N σ)
def seam (a : N σ) := prior g a z ∨ (d ∧ prior g a t)
def graft := endOf g K E (seam g d z t)
def twins (t : N σ) := member g t ∧ ∀ a, prior g a t ↔ prior g a z
def keeps (d : Prop) := d → later g d
theorem fits (k : keeps g d) (h : (d → prior g z t)) :
    branch g (seam g d z t) := by
  refine ⟨?_,?_,?_⟩
  · rintro a (v|⟨m,v⟩)
    · exact ⟨(priorPersistent g _ _ v).1,(priorMember g _ _ v).1,
        mpG (carry (nec% (show prior g a z → seam g d z t a from Or.inl)))
          (priorPersistent g _ _ v).2⟩
    · exact ⟨(priorPersistent g _ _ v).1,(priorMember g _ _ v).1,
        mpG (carry (nec% (show d ∧ prior g a t → seam g d z t a from Or.inr)))
          (both (k m) (priorPersistent g _ _ v).2)⟩
  · rintro a b (v|⟨m,v⟩) i
    · exact Or.inl ((forestLaws g).1 _ _ _ i v)
    · exact Or.inr ⟨m,(forestLaws g).1 _ _ _ i v⟩
  · em_cases l : d
    · have j : ∀ a, seam g d z t a → prior g a t :=
        fun a v => v.elim (fun m => (forestLaws g).1 _ _ _ m (h l)) And.right
      exact fun a b v w => (cutBranch g t).2.2 _ _ (j a v) (j b w)
    · have j : ∀ a, seam g d z t a → prior g a z :=
        fun a v => v.elim id (fun b => False.elim (l b.1))
      exact fun a b v w => (cutBranch g z).2.2 _ _ (j a v) (j b w)
theorem allFits (k : □ (keeps g d)) (h : □ (d → prior g z t)) :
    □ (branch g (seam g d z t)) :=
  modal_K _ _ (modal_K _ _ (nec% (fits g d z t)) k) h
theorem sameCut (a0 : ∃ a : σ, a = a) (l : active g K E) (k : □ (keeps g d))
    (n : ¬d) (h : □ (d → prior g z t)) : twins g z (graft g d K E z t) := by
  refine ⟨isRank g _ _,?_⟩
  have v := box_elim (represents g K E _ a0 (allFits g d z t k h) l)
  exact fun a => ⟨fun i => ((v a).mp i).elim id (fun e => False.elim (n e.1)),
    fun i => (v a).mpr (Or.inl i)⟩
theorem onCut (a0 : ∃ a : σ, a = a) (l : active g K E) (k : □ (keeps g d))
    (m : member g t) (e : later c d) (h : □ (d → prior g z t)) :
    later c (graft g d K E z t = t) := by
  have v := represents g K E _ a0 (allFits g d z t k h) l
  have H : □ (∀ a, prior g a (graft g d K E z t) ↔ seam g d z t a) := v
  have equal : □ (∀ a, prior g a (graft g d K E z t) ↔ seam g d z t a) →
      □ (d → prior g z t) → □ (keeps g d) → member g t → d →
      graft g d K E z t = t := by
    intro v' j b a m
    apply Forest.ext g _ _ (isRank g _ _) a
    have f' : (∀ a, prior g a (graft g d K E z t) ↔ seam g d z t a) →
        (d → prior g z t) → later g d →
        ∀ a, prior g a (graft g d K E z t) ↔ prior g a t := by
      intro w i h' b'
      exact ⟨fun s => ((w b').mp s).elim
        (fun r => (forestLaws g).1 _ _ _ r (i (now (priorPersistent g _ _ r).1 h'))) And.right,
        fun s => (w b').mpr (Or.inr ⟨now (priorPersistent g _ _ s).1 h',s⟩)⟩
    exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% f') v') j) (bare (box_elim b m))
  have u : □ (member g t) := by
    obtain ⟨w,r⟩ := m
    exact modal_K _ _ (nec% (show Bisim.node (base g) w = t → member g t from
      fun i => ⟨w,i⟩)) (necessity_of_identity _ _ r)
  exact mpG (carry (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% equal) (modal_four _ H)) (modal_four _ h)) (modal_four _ k)) u)) e

def lit := prior g z x ∧ prior g z t
def copy (v : N σ) := graft g (lit g z v x) K E z v
theorem remains : keeps g (lit g z t x) :=
  fun m => both (priorPersistent g _ _ m.1).2 (priorPersistent g _ _ m.2).2
theorem edgeTest : □ (lit g z t x → prior g z t) :=
  nec% (show lit g z t x → prior g z t from And.right)
theorem matchCut (a0 : ∃ a : σ, a = a) (l : active g K E)
    (n : ¬prior g z x) : twins g z (copy g K E z x t) :=
  sameCut g _ K E z t a0 l (nec% (remains g z t x)) (fun e => n e.1) (edgeTest g z t x)
theorem arrives (a0 : ∃ a : σ, a = a) (l : active g K E) (m : member g t)
    (h : later c (prior g z x)) (b : later c (prior g z t)) :
    later c (copy g K E z x t = t) :=
  onCut g c _ K E z t a0 l (nec% (remains g z t x)) m (both h b) (edgeTest g z t x)
def edge (t u : N σ) := later c (prior g t u)
def band (t : N σ) := member g t ∧ edge g c z t ∧ edge g c t x
theorem receives (a0 : ∃ a : σ, a = a) (l : active g K E)
    (h : edge g c z x) (b : band g c z x t) :
    edge g c z (copy g K E z x t) ∧ edge g c (copy g K E z x t) x := by
  have v := arrives g c K E z t x a0 l b.1 h b.2.1
  constructor
  · exact mpG (mpG (carry (nec% (show copy g K E z x t = t → prior g z t →
      prior g z (copy g K E z x t) from fun p q => p.symm ▸ q))) v) b.2.1
  · exact mpG (mpG (carry (nec% (show copy g K E z x t = t → prior g t x →
      prior g (copy g K E z x t) x from fun p q => p.symm ▸ q))) v) b.2.2
theorem mapsEdge (a0 : ∃ a : σ, a = a) (l : active g K E)
    (h : edge g c z x) (b : band g c z x t) (e : band g c z x u) (s : later c g)
    (j : prior g t u) : edge g c (copy g K E z x t) (copy g K E z x u) := by
  have v := arrives g c K E z t x a0 l b.1 h b.2.1
  have w := arrives g c K E z u x a0 l e.1 h e.2.1
  have p : copy g K E z x t = t → copy g K E z x u = u → prior g t u →
      prior g (copy g K E z x t) (copy g K E z x u) := by
    intro m n l
    rw [m,n]
    exact l
  exact mpG (mpG (mpG (carry (nec% p)) v) w)
    (GateWords.link _ _ _ s (priorPersistent g _ _ j).2)
theorem noEdge (v : ◇ c) : ¬edge g c t t := by
  intro h
  have p : (c → prior g t t) → ¬c := fun j d => strict g _ (j d)
  exact not_dia_of_box_not _ (modal_K _ _ (nec% p) h) v
theorem distinct (a0 : ∃ a : σ, a = a) (l : active g K E)
    (h : edge g c z x) (b : band g c z x t) (e : band g c z x u) (s : later c g)
    (j : prior g t u) (v : ◇ c) : copy g K E z x t ≠ copy g K E z x u := by
  intro n
  have p := mapsEdge g c K E z t u x a0 l h b e s j
  rw [n] at p
  exact noEdge g c _ v p

#classicism_check fits allFits sameCut onCut remains edgeTest matchCut arrives receives mapsEdge noEdge distinct
#classicism_types fits allFits sameCut onCut remains edgeTest matchCut arrives receives mapsEdge noEdge distinct
end Classicism.CutSwitch
