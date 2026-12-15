import DenseSubset
namespace Classicism.DecideFields
open Heights Uniform RegularNames
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (g p : Prop)
def split := core g p ∧ core g (¬p)
def atom := later g (∀ a, ¬split g a)
def fixed := later g p ∨ later g (¬p)
def can := ∀ a, poss g (fixed g a)
theorem persists (t : split g p) : later g (split g p) := both (again t.1) (again t.2)
theorem incompat (u : g) (s : split g p) : ¬fixed g p := by
  rintro (b|b)
  · exact now u s.2 (mpG (carry (nec% (show p → ¬¬p from fun k a => a k))) b)
  · exact now u s.1 b
theorem mck (h : ∀ a, ¬split g a) : can g := by
  intro a n
  apply h a
  constructor
  · exact mpG (carry (nec% (show ¬fixed g a → poss g a from
      fun k b => k (Or.inr b)))) n
  · have f : ¬fixed g a → poss g (¬a) := by
      intro k t
      apply k
      left
      exact mpG (carry (nec% (show ¬¬a → a from fun j => by
        em_cases b : a
        · exact b
        · exact False.elim (j b)))) t
    exact mpG (carry (nec% f)) n
theorem reverse (a : can g) : ∀ b, ¬split g b :=
  fun b t => a b (mpG (mpG (carry (nec% (incompat g b))) (trueThere g)) (persists g b t))
theorem criterion : atom g ↔ later g (can g) :=
  ⟨mpG (carry (nec% (mck g))),
    mpG (carry (nec% (reverse g)))⟩
theorem retains (k : fixed g p) : later g (fixed g p) :=
  k.elim (fun t => mpG (carry (nec% (show later g p → fixed g p from
    Or.inl))) (again t)) (fun t => mpG (carry (nec% (show later g (¬p) → fixed g p
      from Or.inr))) (again t))
theorem often (t : atom g) : firm g (fixed g p) :=
  mpG (carry (nec% (show can g → poss g (later g (fixed g p)) from fun k =>
    liftPoss (carry (nec% (retains g p))) (k p)))) ((criterion g).mp t)

def settled := fixed g p ∨ split g p
theorem keeps (k : settled g p) : later g (settled g p) :=
  k.elim (fun t => mpG (carry (nec% (show fixed g p → settled g p from
    Or.inl))) (retains g p t)) (fun t => mpG (carry (nec% (show split g p → settled g p
      from Or.inr))) (persists g p t))
theorem achieve (u : g) : poss g (settled g p) := by
  em_cases h : split g p
  · exact here u (Or.inr h)
  · intro n
    apply h
    have t := mpG (carry (nec% (show ¬settled g p → ¬fixed g p from
      fun k b => k (Or.inl b)))) n
    constructor
    · exact mpG (carry (nec% (show ¬fixed g p → poss g p from
        fun k b => k (Or.inr b)))) t
    · have f : ¬fixed g p → poss g (¬p) := by
        intro k w
        apply k
        left
        exact mpG (carry (nec% (show ¬¬p → p from fun j => by
          em_cases b : p
          · exact b
          · exact False.elim (j b)))) w
      exact mpG (carry (nec% f)) t
theorem settle : firm g (settled g p) :=
  mpG (carry (nec% (show g → poss g (later g (settled g p)) from fun u =>
    liftPoss (carry (nec% (keeps g p))) (achieve g p u)))) (trueThere g)
theorem yes (u : g) (k : settled g p) (h : firm g p) : p := by
  rcases k with (t|t)|t
  · exact now u t
  · exact False.elim (realize u h t)
  · exact False.elim (now u h (mpG (mpG (carry (nec% (show g → split g p → ¬later g p from
      fun b s e => incompat g p b s (Or.inl e)))) (trueThere g)) (persists g p t)))
variable (D P : ι → Prop)
def state (x : ι) := settled g (P x)
def lock (x : ι) := fixed g (P x)
def assigns := ∀ Q, firm g (each D (state g Q))
def decides := ∀ Q, firm g (each D (lock g Q))
theorem classify (t : test g D) : assigns g D :=
  fun Q => t _ (carry (nec% (show ∀ x, D x → firm g (state g Q x) from
    fun x _ => settle g (Q x))))
theorem infer (u : g) (y : each D (state g P)) (t : ∀ x, D x → firm g (P x)) :
    each D P := fun x e => yes g _ u (y x e) (t x e)
theorem recover (t : assigns g D) : test g D := by
  intro Q b
  have j : later g (each D (state g Q) → each D Q) :=
    mpG (mpG (carry (nec% (show g → (∀ x, D x → firm g (Q x)) →
      each D (state g Q) → each D Q from fun a k d => infer g D Q a d k)))
      (trueThere g)) b
  exact liftFirm j (t Q)
theorem equivalence : pack g D ↔ later g (assigns g D) :=
  ⟨mpG (carry (nec% (classify g D))),mpG (carry (nec% (recover g D)))⟩
theorem strong (a : atom g) (t : test g D) : decides g D :=
  fun Q => t _ (mpG (carry (nec% (show atom g → ∀ x, D x → firm g (lock g Q x) from
    fun j _ _ => often g _ j))) (again a))
theorem less (t : decides g D) : assigns g D :=
  fun Q => liftFirm (carry (nec% (show each D (lock g Q) → each D (state g Q)
    from fun j i w => Or.inl (j i w)))) (t Q)
theorem atomic (a : atom g) : pack g D ↔ later g (decides g D) :=
  ⟨mpG (mpG (carry (nec% (strong g D))) (again a)),
    fun h => (equivalence g D).mpr (mpG (carry (nec% (less g D))) h)⟩

#classicism_check persists incompat mck reverse criterion retains often keeps achieve settle yes classify infer recover equivalence strong less atomic
#classicism_types persists incompat mck reverse criterion retains often keeps achieve settle yes classify infer recover equivalence strong less atomic
end Classicism.DecideFields
