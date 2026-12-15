import LooseBranch
import GuardCompare
namespace Classicism.DenseFilter
open Heights RegularNames Uniform GuardCompare Escape BothTests
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
variable (g c p : Prop)
def dense := later c g ∧ core g c
theorem kept (h : dense g c) : □ (dense g c) :=
  modal_K _ _ (modal_K _ _ (nec% (show later c g → core g c → dense g c from
    And.intro)) (bare h.1)) (bare h.2)
theorem higher (s : later c g) (t : poss c p) : poss g p := fun b => t (narrow s b)
theorem hit (h : dense g c) (e : poss g (later g p)) : poss c p := by
  intro n
  have a : poss g c → later c (¬p) → ¬later g p := by
    intro m j k
    apply m
    exact mpG (mpG (carry (nec% (show p → (c → ¬p) → ¬c from
      fun x b y => b y x))) k) (carry j)
  exact e (mpG (mpG (carry (nec% a)) h.2) (carry (bare n)))
theorem down (h : dense g c) (k : firm g p) : firm c (later g p) := by
  have a : dense g c → poss g (later g p) → poss c (later c (later g p)) := by
    intro d t
    apply hit g c (later c (later g p)) d
    exact liftPoss (carry (nec% (show later g p → later g (later c (later g p)) from
      fun v => carry (bare (g := c) (carry (bare v)))))) t
  exact mpG (mpG (carry (nec% a)) (carry (kept g c h))) (narrow h.1 k)
theorem forward (h : dense g c) (k : firm g p) : firm c p :=
  liftFirm (mpG (carry (nec% (show g → later g p → p from now))) h.1) (down g c p h k)
theorem along (s : later c g) (t : poss c (later c p)) : poss g (later g (c → p)) :=
  higher g c _ s (liftPoss (carry (nec% (show later c p → later g (c → p)
    from carry))) t)
theorem back (h : dense g c) (k : firm c p) : firm g (c → p) := by
  have a : dense g c → firm c p → poss g c → poss g (later g (c → p)) := by
    intro b u e
    apply flatten
    exact liftPoss (mpG (mpG (carry (nec% (show later c g → firm c p → c →
      poss g (later g (c → p)) from fun s t i => along g c p s (now i t))))
      (carry (bare b.1))) (carry (bare u))) e
  exact mpG (mpG (mpG (carry (nec% a)) (carry (kept g c h))) (carry (bare k))) h.2

variable (A P : ι → Prop)
def ifThere (x : ι) := c → P x
theorem across (h : dense g c) (s : steady g A) (t : pointwise c A P) :
    ∀ x, A x → firm g (ifThere c P x) := by
  intro x w
  have k : later c (firm c (P x)) :=
    mpG (mpG (carry (nec% (show (∀ i, A i → firm c (P i)) → A x → firm c (P x) from
      fun f => f x))) t) (narrow h.1 (s _ w))
  exact back g c _ h (mpG (mpG (carry (nec% (show c → firm c (P x) →
    poss c (later c (P x)) from now))) (trueThere c)) k)
theorem testAt (h : dense g c) (s : later g (steady g A)) (t : test g A) : test c A := by
  intro Q k
  have v : pointwise g A (ifThere c Q) :=
    mpG (mpG (mpG (carry (nec% (across g c A Q))) (carry (kept _ _ h))) s) (carry (bare k))
  exact liftFirm (mpG (carry (nec% (show c → each A (ifThere c Q) → each A Q from
    fun b y i d => y i d b))) (trueThere c)) (forward g c _ h (t _ v))
theorem passes (h : dense g c) (s : later g (steady g A)) (k : pack g A) : pack c A :=
  mpG (mpG (mpG (carry (nec% (testAt g c A))) (carry (kept _ _ h))) (carry (bare s)))
    (narrow h.1 k)
theorem tighten (s : later c g) (k : later g (tight g A)) : later c (tight c A) :=
  mpG (mpG (carry (nec% (show later c g → tight g A → tight c A from
    fun b t => ⟨relSteady b _ t.1,relWI b _ t.2⟩))) (again s)) (narrow s k)
theorem shrinks (h : dense g c) (k : small g A) : small c A :=
  ⟨passes g c A h (mpG (carry (nec% (show tight g A → steady g A from
    And.left))) k.2) k.1,tighten g c A h.1 k.2⟩

def stays (i : ι) := later g (P i)
theorem cross (h : dense g c) (t : pointwise g A P) : pointwise c A (stays g P) :=
  mpG (mpG (carry (nec% (show dense g c → (∀ i, A i → firm g (P i)) →
    ∀ i, A i → firm c (stays g P i) from fun b k i y => down g c _ b (k i y))))
    (carry (kept _ _ h))) (narrow h.1 t)
theorem miss (u : g) (t : escaping g A P) (w : wi g A) : ¬each A (stays g P) :=
  fun e => now u t.2 (mpG (carry (nec% (show each A P → ¬¬each A P from
    fun i d => d i))) (w P e))
def frequent := later g (poss c (wi g A))
theorem excluded (h : dense g c) (r : frequent g c A) (t : escaping g A P) :
    escaping c A (stays g P) := by
  refine ⟨cross g c A P h t.1,?_⟩
  have y : later g (wi g A → ¬each A (stays g P)) :=
    mpG (mpG (carry (nec% (miss g A P))) (trueThere g)) (escapeStays g A P t)
  exact mpG (mpG (carry (nec% (show later c (wi g A → ¬each A (stays g P)) →
    poss c (wi g A) → poss c (¬each A (stays g P)) from liftPoss)))
    (again (narrow h.1 y))) (narrow h.1 r)
theorem none (u : g) (h : dense g c) (r : frequent g c A) (k : pack c A) : ¬found g A := by
  rintro ⟨Q,t⟩
  have z : escaping c A (stays g Q) := excluded g c A Q h r t
  exact now u r (mpG (mpG (mpG (carry (nec% (show c → escaping c A (stays g Q) →
    test c A → ¬ wi g A from fun f a b _ => incompatible _ _ _ f a b)))
      (trueThere c)) (escapeStays _ _ _ z)) k)
theorem reflects (h : dense g c) (r : frequent g c A) (k : pack c A) : pack g A :=
  (classified g A).mpr (mpG (mpG (mpG (mpG (carry (nec% (none g c A))) (trueThere g))
    (carry (kept _ _ h))) (again r)) (carry (bare k)))
theorem often (h : dense g c) (w : later g (wi g A)) : frequent g c A := by
  have t : later c (wi g A) → poss g c → poss c (wi g A) := fun a d b =>
    d (mpG (mpG (carry (nec% (show (c → wi g A) → (c → ¬wi g A) → ¬c from
      fun j m f => m f (j f)))) (carry a)) (carry b))
  exact mpG (mpG (carry (nec% t)) (carry (bare (narrow h.1 w)))) h.2
theorem stable (h : dense g c) (k : later g (tight g A)) :
    pack c A ↔ pack g A :=
  ⟨reflects g c A h (often g c A h (mpG (carry (nec% (show tight g A → wi g A from
    And.right))) k)),passes g c A h (mpG (carry (nec% (show tight g A → steady g A
      from And.left))) k)⟩

#classicism_check kept higher hit down forward along back across testAt passes tighten shrinks cross miss excluded none reflects often stable
#classicism_types kept higher hit down forward along back across testAt passes tighten shrinks cross miss excluded none reflects often stable
end Classicism.DenseFilter
