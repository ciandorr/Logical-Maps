import EventOrder
namespace Classicism.HeightBasis
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim Latent CofinalPart
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D σ) (q r : σ → D σ) (g : Prop) (b x : σ)
def level (y z : σ) := ∀ d, q y d ↔ q z d
def fresh (z : σ) := g ∧ ¬r z x
def image (D' : D σ) (f : σ → Prop) (v : Prop) := ∃ z, D' z ∧ f z = v
def baseBy (D' : D σ) (f : σ → Prop) :=
    (∀ z, D' z → f z) ∧ ∀ p : Prop, p → ∃ z, D' z ∧ later (f z) p
def tailStep (D' : D σ) := ∀ c : Prop, ¬c → later c g → ∃ z, D' z ∧ later c (r z x)
theorem steps (w : falls A q r g b) (h : tail A q b x) :
    tailStep r g x (cell A q x) := by
  intro c f l
  obtain ⟨z,i,k,d⟩ := w x h c f l
  exact ⟨z,⟨i.1,d⟩,k⟩
theorem byExclusion (D' : D σ) (f : σ → Prop)
    (h : tailStep r g x D') (t : ∀ z, D' z → f z)
    (m : ∀ z, D' z → later (f z) (fresh r g x z)) : baseBy D' f := by
  refine ⟨t,?_⟩
  intro p u
  obtain ⟨z,d,k⟩ := h (g ∧ ¬p) (fun l => l.2 u) (nec% (show g ∧ ¬p → g from And.left))
  have v : (g ∧ ¬p → r z x) → fresh r g x z → p := by
    intro a i
    em_cases e : p
    · exact e
    · exact False.elim (i.2 (a ⟨i.1,e⟩))
  exact ⟨z,d,GateWords.link _ _ _ (m z d) (modal_K _ _ (nec% v) k)⟩
def orderedRanks := ∀ z y, r z y → ¬level q z y
theorem raw (w : falls A q r g b) (h : tail A q b x) (u : g)
    (k : orderedRanks q r) : baseBy (cell A q x) (fresh r g x) :=
  byExclusion r g x _ _ (steps A q r g b x w h)
    (fun z v => ⟨u,fun e => k z x e v.2⟩) (fun _ _ => trueThere _)
def same (z : σ) := g ∧ level q z x
theorem atHeight (w : falls A q r g b) (h : tail A q b x) (u : g)
    (k : later g (orderedRanks q r)) : baseBy (cell A q x) (same q g x) := by
  apply byExclusion r g x _ _ (steps A q r g b x w h) (fun _ v => ⟨u,v.2⟩)
  intro z _
  have l : (g → orderedRanks q r) → same q g x z → fresh r g x z :=
    fun a i => ⟨i.1,fun e => a i.1 z x e i.2⟩
  exact modal_K _ _ (nec% l) k
theorem refine (D' : D σ) (f : σ → Prop) (v : baseBy D' f) :
    MaskBasis.base (image D' f) := by
  intro p u
  obtain ⟨z,d,h⟩ := v.2 p u
  exact ⟨_,⟨z,d,rfl⟩,v.1 z d,h⟩
theorem noMeet (D' : D σ) (f : σ → Prop) (v : baseBy D' f) (n : ¬vicinity)
    (p : Prop) (u : p) (w : ∀ z, D' z → later p (f z)) : False := by
  obtain ⟨r,t,h⟩ := anywhere p n u
  obtain ⟨z,d,k⟩ := v.2 r t
  have m := GateWords.link _ _ _ (w z d) k
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show (p → r) → ¬(p ∧ ¬◇r)
    from fun j b => b.2 (dia_intro r (j b.1)))) m) h
theorem smallIndex (D' : D σ) (f : σ → Prop) (v : baseBy D' f) (n : ¬vicinity)
    (w : boundedWO) : ¬ ordered D' := by
  intro l
  obtain ⟨p,u,t⟩ := boundGraph D' w l (fun i r => r = f i)
    (fun _ _ _ _ a b => a.trans b.symm) (fun i r d a => (Iff.of_eq a).mpr (v.1 i d))
  exact noMeet D' f v n p u (fun i d => t i _ d rfl)

variable (G : σ → D Prop) (p : Prop)
def guardsClass (C : D σ) := ∀ z y u v, C z → C y → G z u → G y v → u → v →
    later (u ∧ v ∧ g) (level q z y)
theorem uses (x : σ) (a : cell (part A r G p) q x x) :
    ∃ t, G x t ∧ t ∧ later p t := (refineField A r G p x a.1).2
theorem unguarded (m : CofinalPart.guards g p) (n : ¬vicinity)
    (w : falls (part A r G p) q r g b) (h : tail (part A r G p) q b x)
    (k : later g (orderedRanks q r)) : ¬ guardsClass q g G (cell (part A r G p) q x) := by
  intro c
  have a : cell (part A r G p) q x x := ⟨h.1,fun _ => Iff.rfl⟩
  obtain ⟨t,u,e,l⟩ := uses A q r G p x a
  apply noMeet _ _ (atHeight _ q r g b x w h (now m.1 m.2) k) n p m.1
  intro z d
  obtain ⟨s,v,j,y⟩ := (refineField A r G p z d.1).2
  exact both m.2 (GateWords.link _ _ _ (both y (both l m.2)) (c z x s t d a v u j e))
theorem underGuard (p' : Prop)
    (w : falls (part A r G p) q r g b) (h : tail (part A r G p) q b x)
    (k : later g (orderedRanks q r)) (a : p') :
    ∃ z u v, cell (part A r G p) q x z ∧ G z u ∧ G x v ∧ u ∧ v ∧ later p (u ∧ v) ∧
      later (same q g x z) p' ∧ later (g ∧ ¬p') (r z x) := by
  obtain ⟨z,d,l⟩ := steps _ q r g b x w h (g ∧ ¬p') (fun i => i.2 a)
    (nec% (show g ∧ ¬p' → g from And.left))
  obtain ⟨u,j,i,s⟩ := (refineField A r G p z d.1).2
  obtain ⟨v,f,o,h'⟩ := (refineField A r G p x h.1).2
  have t : (g ∧ ¬p' → r z x) → (g → orderedRanks q r) → same q g x z → p' := by
    intro b c e
    em_cases e' : p'
    · exact e'
    · exact False.elim (c e.1 z x (b ⟨e.1,e'⟩) e.2)
  exact ⟨z,u,v,d,j,f,i,o,both s h',modal_K _ _ (modal_K _ _ (nec% t) l) k,l⟩

#classicism_check steps byExclusion raw atHeight refine noMeet smallIndex uses unguarded underGuard
#classicism_types steps byExclusion raw atHeight refine noMeet smallIndex uses unguarded underGuard
end Classicism.HeightBasis
