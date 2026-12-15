import Latent
namespace Classicism.NoLanding
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim Latent CurrentHeight
set_option linter.unusedSectionVars false
variable {σ α : Type} [Ty σ] [Ty α]
variable (A : D σ) (r : σ → D σ) (c : Prop)
def belowAgain := ∀ x, A x → ∃ z, A z ∧ later c (r z x)
def away (a : σ) := ∀ x, A x → later c (x ≠ a)
def outside (a : σ) := ∀ x, A x → later c (¬ r x a)
theorem noEdge (a : σ) (k : wi c (fun y => r y a))
    (l : ∀ b, r b a → away A c b) : outside A r c a := by
  intro x v
  have m := k (fun y => x ≠ y) (fun y h => l y h x v)
  exact mpG (carry (nec% (show (∀ y, r y a → x ≠ y) → ¬r x a
    from fun f d => f x d rfl))) m
theorem noEq (a : σ) (h : belowAgain A r c) (b : outside A r c a) : away A c a := by
  intro x v
  obtain ⟨z,u,k⟩ := h x v
  have l : r z x → ¬r z a → x ≠ a := fun t n e => n (e ▸ t)
  exact mpG (mpG (carry (nec% l)) k) (b z u)
theorem allAway (B : D σ) (h : belowAgain A r c)
    (w : internalWF r B) (t : ∀ a, B a → wi c (fun y => r y a)) :
    ∀ a, B a → away A c a :=
  w (away A c) (fun a k u => noEq A r c a h (noEdge A r c a (t a k) u))
theorem impossible (a : σ) (m : ◇ c) (u : A a) (h : away A c a) : False := by
  have j := mpG (carry (nec% (show a ≠ a → False from fun n => n rfl))) (h a u)
  have k := modal_K _ _ (nec% (show (c → False) → ¬ c from fun b => b)) j
  exact not_dia_of_box_not c k m
variable (g : Prop)
def settled (a : Tree α) := wi c (segment g a)
theorem inherits (s : later c g) (a b : Tree α) (i : settled c g a) (l : prior g b a) :
    settled c g b := by
  intro P h
  have v : ∀ y, segment g a y → later c (prior g y b → P y) := by
    intro y k
    rcases (forestLaws g).2.1 y b a k l with e|e|e
    · rw [e]
      exact carry (nec% (show prior g b b → P b from fun d => False.elim (strict g _ d)))
    · exact mpG (carry (nec% (show P y → prior g y b → P y from fun w _ => w))) (h y e)
    · exact mpG (carry (nec% (show prior g b y → prior g y b → P y from
        fun w d => False.elim (strict g _ ((forestLaws g).1 _ _ _ w d)))))
        (GateWords.link _ _ _ s (priorPersistent g _ _ e).2)
  exact mpG (mpG (carry (nec% (show prior g b a →
      (∀ y, segment g a y → prior g y b → P y) → ∀ y, segment g b y → P y from
    fun t f y w => f y ((forestLaws g).1 _ _ _ w t) w)))
    (GateWords.link _ _ _ s (priorPersistent g _ _ l).2)) (i _ v)
variable (T : D (Tree α))
theorem avoids (s : later c g) (h : belowAgain T (prior g) c) (a : Tree α)
    (k : settled c g a) : away T c a :=
  allAway T (prior g) c (settled c g) h
    (BranchCore.wf (prior g) _ (inherits c g s) (fun x _ => wellFounded g x))
    (fun _ d => d) a k
theorem cannot (s : later c g) (h : belowAgain T (prior g) c) (a : Tree α)
    (m : ◇ c) (u : T a) : ¬settled c g a :=
  fun k => impossible T c a m u (avoids c g T s h a k)

variable (B : D (Tree α)) (q : Tree α → D (Tree α)) (b : Tree α)
theorem descent (s : later c g) (d : ¬c) (w : falls B q (prior g) g b) :
    belowAgain (tail B q b) (prior g) c := by
  intro x i
  obtain ⟨z,v,k,_⟩ := w x i c d s
  exact ⟨z,v,k⟩
theorem subevent (n : ¬vicinity) (d : ◇ c) :
    ∃ t : Prop, ¬t ∧ ◇ t ∧ later t c := by
  em_cases u : c
  · obtain ⟨p,h,m⟩ := anywhere c n u
    exact ⟨_,(show ¬(c ∧ ¬◇p) from fun z => z.2 (dia_intro p h)),m,
      nec% (show c ∧ ¬◇p → c from And.left)⟩
  · exact ⟨c,u,d,trueThere c⟩
theorem separates (n : ¬vicinity) (s : later c g) (w : falls B q (prior g) g b)
    (a : Tree α) (k : settled c g a) : away (tail B q b) c a := by
  intro x v
  em_cases t : ◇ (c ∧ x = a)
  · obtain ⟨d,i,f,j⟩ := subevent _ n t
    have h := mpG (carry (nec% (show c ∧ x = a → c from And.left))) j
    have m := GateWords.link _ _ _ h s
    have o := avoids d g _ m (descent d g B q b m i w) a (GuardCompare.relWI h _ k) x v
    have z := mpG (carry (nec% (show c ∧ x = a → x = a from And.right))) j
    have l := mpG (mpG (carry (nec% (show x ≠ a → x = a → False from fun u => u))) o) z
    exact False.elim (not_dia_of_box_not d (modal_K _ _
      (nec% (show (d → False) → ¬d from fun e => e)) l) f)
  · exact modal_K _ _ (nec% (show ¬(c ∧ x = a) → c → x ≠ a from
      fun e i h => e ⟨i,h⟩)) (box_not_of_not_dia _ t)
theorem universalExclusion (n : ¬vicinity) (t : transitive q) (z : RC (Tree α))
    (u : limits B q (missed (allAt (Tree α)) g)) (l : positional B q (prior g)) :
    ∃ a, B a ∧ ∀ c : Prop, later c g → ∀ y : Tree α, settled c g y → away (tail B q a) c y := by
  obtain ⟨x,p,h⟩ := fromLimits B q g t z u
  exact ⟨x,p,fun c s => separates c g B q x n s
    (fall B q _ g x h l (forestLaws g).2.2.1)⟩
theorem noPart (n : ¬vicinity) (s : later c g) (w : falls B q (prior g) g b)
    (a : Tree α) (k : tail B q b a) (m : ◇ c) : ¬settled c g a :=
  fun h => impossible _ c a m k (separates c g B q b n s w a h)

#classicism_check noEdge noEq allAway impossible inherits avoids cannot descent subevent separates universalExclusion noPart
#classicism_types noEdge noEq allAway impossible inherits avoids cannot descent subevent separates universalExclusion noPart
end Classicism.NoLanding
