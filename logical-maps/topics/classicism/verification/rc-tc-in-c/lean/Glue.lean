import GuardCompare

namespace Classicism.Glue
open PersistentChain Heights UniversalHeight GuardCompare
set_option linter.unusedSectionVars false
variable {α σ τ ι : Type} [Ty α] [Ty σ] [Ty τ] [Ty ι]
variable {g p q : Prop} (X Y : α → Prop)

def part (g p : Prop) := later p g ∧ later g (¬ p → later g (¬ p))
def split (g p q : Prop) := part g p ∧ part g q ∧ later g (p ∨ q)
def joined (p q : Prop) (x : α) := (p ∧ X x) ∨ (q ∧ Y x)
def sameOn (p q : Prop) := p → q → ∀ x, X x ↔ Y x

theorem overlap (v : wi p X) (k : steady q Y) (e : ∀ x, X x → Y x) :
    later g (p → q → ∀ x, X x → Y x) := by
  have h := v (fun x => q → Y x) (fun x a => carry (k x (e x a)))
  exact mpG (carry (nec% (show (p → ∀ x, X x → q → Y x) → p → q → ∀ x, X x → Y x from
    fun f a b x t => f a x t b))) (carry h)

theorem identical (ux : wi p X) (vx : steady p X) (uy : wi q Y) (vy : steady q Y)
    (e : ∀ x, X x ↔ Y x) : later g (sameOn X Y p q) :=
  mpG (mpG (carry (nec% (show (p → q → ∀ x, X x → Y x) →
    (q → p → ∀ x, Y x → X x) → sameOn X Y p q from
    fun a b i j x => ⟨a i j x,b j i x⟩))) (overlap X Y ux vy (fun x => (e x).mp)))
    (overlap Y X uy vx (fun x => (e x).mpr))

theorem unionSteady (l : p → steady p X) (m : q → steady q Y)
    (a : ¬p → later g (¬p)) (b : ¬q → later g (¬q)) (d : later g (p ∨ q))
    (e : sameOn X Y p q) : steady g (joined X Y p q) := by
  intro x t
  have u : later g (p → X x) := by
    em_cases i : p
    · apply carry
      apply l i
      exact t.elim (fun z => z.2) (fun z => (e i z.1 x).mpr z.2)
    · exact mpG (carry (nec% (show ¬p → p → X x from fun n f => False.elim (n f)))) (a i)
  have v : later g (q → Y x) := by
    em_cases j : q
    · apply carry
      apply m j
      exact t.elim (fun z => (e z.1 j x).mp z.2) (fun z => z.2)
    · exact mpG (carry (nec% (show ¬q → q → Y x from fun n f => False.elim (n f)))) (b j)
  exact mpG (mpG (mpG (carry (nec% (show p ∨ q → (p → X x) → (q → Y x) →
    joined X Y p q x from fun w f h => w.elim (fun i => Or.inl ⟨i,f i⟩)
      (fun j => Or.inr ⟨j,h j⟩)))) d) u) v

theorem onPart (P : α → Prop) (s : later p g) (a : ¬p → later g (¬p))
    (l : p → wi p X) (k : p → ∀ x, X x → later g (P x)) :
    later g (p → ∀ x, X x → P x) := by
  em_cases i : p
  · exact carry (l i P (fun x b => narrow s (k i x b)))
  · exact mpG (carry (nec% (show ¬p → p → ∀ x, X x → P x from
      fun h j => False.elim (h j)))) (a i)

theorem unionWI (l : p → wi p X) (m : q → wi q Y) (s : later p g) (t : later q g)
    (a : ¬p → later g (¬p)) (b : ¬q → later g (¬q)) :
    wi g (joined X Y p q) := by
  intro P k
  have u := onPart X P s a l (fun i x z => k x (Or.inl ⟨i,z⟩))
  have v := onPart Y P t b m (fun j x z => k x (Or.inr ⟨j,z⟩))
  exact mpG (mpG (carry (nec% (show (p → ∀ x, X x → P x) → (q → ∀ x, Y x → P x) →
    ∀ x, joined X Y p q x → P x from fun f h x w =>
      w.elim (fun z => f z.1 x z.2) (fun z => h z.1 x z.2)))) u) v

variable (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
    (Z J : (σ → Prop) → Prop)

theorem pieces (s : split g p q) (a : movable R K g p Z) (b : movable R K g q J)
    (e : sameOn Z J p q) (v : ¬p → later g (¬p)) (w : ¬q → later g (¬q)) :
    initial g R K (joined Z J p q) ∧ steady g (joined Z J p q) ∧ wi g (joined Z J p q) := by
  refine ⟨⟨?_,?_⟩,unionSteady Z J (fun i => (now i a).2.1)
    (fun j => (now j b).2.1) v w s.2.2 e,
    unionWI Z J (fun i => (now i a).2.2) (fun j => (now j b).2.2)
      s.1.1 s.2.1.1 v w⟩
  · intro x h
    exact h.elim (fun k => (now k.1 a).1.1 x k.2) (fun k => (now k.1 b).1.1 x k.2)
  · intro x y h t
    exact h.elim (fun k => Or.inl ⟨k.1,(now k.1 a).1.2 x y k.2 t⟩)
      (fun k => Or.inr ⟨k.1,(now k.1 b).1.2 x y k.2 t⟩)

theorem stick (u : p) (v : q) (s : split g p q)
    (a : movable R K g p Z) (b : movable R K g q J) (e : ∀ x, Z x ↔ J x) :
    closedCut g R K (joined Z J p q) := by
  have k : later g (sameOn Z J p q) := identical Z J (now u a).2.2 (now u a).2.1
    (now v b).2.2 (now v b).2.1 e
  have r : later g (split g p q) := both (both (carry (bare s.1.1)) (again s.1.2))
    (both (both (carry (bare s.2.1.1)) (again s.2.1.2)) (again s.2.2))
  exact mpG (mpG (mpG (mpG (mpG (mpG
    (carry (nec% (pieces (g := g) (p := p) (q := q) R K Z J))) r)
    (carry (bare a))) (carry (bare b))) k) s.1.2) s.2.1.2


variable (S : τ → τ → Prop) (L : (τ → Prop) → τ → Prop)
    (V : ι → ι → Prop) (N : (ι → Prop) → ι → Prop)

theorem minimum (u : p) (v : q) (s : split g p q)
    (h : active g R K) (j : active p S L) (i : active q V N) :
    onto R K S L g p ∨ onto R K V N g q := by
  em_cases l : onto R K S L g p
  · exact Or.inl l
  · em_cases r : onto R K V N g q
    · exact Or.inr r
    · obtain ⟨C,c,f⟩ := upgrade R K S L u s.1.1 h j l
      obtain ⟨D,d,z⟩ := upgrade R K V N v s.2.1.1 h i r
      have b := stick R K C D u v s c d (fun x => (f x).symm.trans (z x))
      obtain ⟨a,w,t,_⟩ := bounded g R K _ (now u s.1.1) b h
      exact False.elim (t (Or.inl ⟨u,(f a).mp w⟩))

#classicism_check overlap identical unionSteady onPart unionWI pieces stick minimum
#classicism_types overlap identical unionSteady onPart unionWI pieces stick minimum
end Classicism.Glue
