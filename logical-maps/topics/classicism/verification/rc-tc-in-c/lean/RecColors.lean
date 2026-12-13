import GuardRec
import LexOrder
namespace Classicism.RecColors
open FutureRec ExtendGuard GuardRec LexOrder MaskTest
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (A : D ι) (r : ι → D ι) (J : D Prop) (T : D σ) (E : σ → D σ)
def allowed (a : ι) (p : Prop) := A a ∧ J p ∧ p ∧ reached r p a
def used (H : Label ι → D σ) (x : σ) :=
    ∃ a p, allowed A r J a p ∧ H (mark a p) x
def free (H : Label ι → D σ) (x : σ) :=
    T x ∧ ∀ y, used A r J H y → ¬ E x y
def request (_ : Label ι) (H : Label ι → D σ) (x : σ) :=
    free A r J T E H x ∨ ¬ ∃ y, free A r J T E H y
def misses :=
    ∀ F : ι → Prop → D σ, (∀ a p x y, A a → J p → F a p x → F a p y → x = y) →
      ∃ x, T x ∧ ∀ a p y, A a → J p → F a p y → ¬ E x y
def palette (F : ι → Prop → D σ) :=
    (∀ a p, allowed A r J a p → Row (F a p) ∧ ∀ x, F a p x → T x) ∧
    ∀ a p b q x y, allowed A r J a p → allowed A r J b q → r b a → □ (q → p) →
      F a p x → F b q y → ¬ E x y

theorem serial (e : ∃ z : σ, z = z) (i : Label ι) (H : Label ι → D σ) :
    ∃ x, request A r J T E i H x := by
  em_cases h : ∃ y, free A r J T E H y
  · exact h.elim fun y k => ⟨y,Or.inl k⟩
  · exact e.elim fun y _ => ⟨y,Or.inr h⟩

theorem available (m : misses A J T E) (H : Label ι → D σ)
    (u : ∀ b x y, H b x → H b y → x = y) : ∃ x, free A r J T E H x := by
  obtain ⟨x,t,v⟩ := m (fun a p => H (mark a p)) (fun _ _ _ _ _ _ => u _ _ _)
  refine ⟨x,t,?_⟩
  rintro y ⟨a,p,k,d⟩
  exact v _ _ _ k.1 k.2.1 d

theorem color (rc : RC σ) (m : misses A J T E) : ∃ F, palette A r J T E F := by
  obtain ⟨z,_,_⟩ := m (fun _ _ _ => False) (fun _ _ _ _ _ _ h => False.elim h)
  obtain ⟨G,h⟩ := GuardRec.choose r rc (request A r J T E) (serial A r J T E ⟨z,rfl⟩)
  have d : ∀ i x, G i x → free A r J T E (cut (edge r) G i) x := by
    intro i x k
    have u : ∀ b x y, cut (edge r) G i b x → cut (edge r) G i b y → x = y := by
      intro b a c e f
      obtain ⟨_,_,t⟩ := (h b).1
      exact (t _ e.2).trans (t _ f.2).symm
    exact ((h i).2 x k).elim id (fun n => False.elim (n (available A r J T E m _ u)))
  refine ⟨fun a p => G (mark a p),fun _ _ _ => ⟨(h _).1,fun _ k => (d _ _ k).1⟩,?_⟩
  intro a p b q x y _ l t w f g
  exact (d _ _ f).2 y ⟨b,q,l,⟨b,q,a,p,rfl,rfl,l.2.2.1,w,t,l.2.2.2⟩,g⟩

def returns (F : ι → Prop → D σ) (a : ι) (x : σ) :=
  ∀ p, J p → ∃ q, allowed A r J a q ∧ □ (q → p) ∧ F a q x
def repeated (F : ι → Prop → D σ) := ∀ a, A a → ∃ x, returns A r J F a x
def copy (H : ι → D σ) :=
  (∀ a, A a → Row (H a) ∧ ∀ x, H a x → T x) ∧
  ∀ a b x y, A a → A b → r b a → H a x → H b y → ¬E x y
theorem recover (F : ι → Prop → D σ) (w : palette A r J T E F)
    (k : repeated A r J F) (u : ∃ p, J p) (rc : RC σ) : ∃ H, copy A r T E H := by
  obtain ⟨K,s⟩ := hasSelector rc
  obtain ⟨v,bv⟩ := u
  let H := fun a x => returns A r J F a x ∧ K (returns A r J F a) x
  refine ⟨H,?_,?_⟩
  · intro a h
    obtain ⟨z,t,m,e⟩ := s _ (k a h)
    refine ⟨⟨z,⟨t,m⟩,fun _ o => e _ o.2⟩,?_⟩
    intro x f
    obtain ⟨p,l,_,g⟩ := f.1 _ bv
    exact (w.1 _ _ l).2 x g
  · intro a b x y _ _ l f g
    obtain ⟨p,k,_,h⟩ := f.1 _ bv
    obtain ⟨q,t,d,c⟩ := g.1 _ k.2.1
    exact w.2 _ _ _ _ _ _ k t l d h c
def covers := ∀ a p, A a → J p → ∃ q, allowed A r J a q ∧ □ (q → p)
def small (D' : D σ) :=
  ∀ U : σ → D Prop, (∀ x, D' x → ∃ p, J p ∧ U x p) →
    ∃ q, J q ∧ ∀ x, D' x → ∃ p, U x p ∧ J p ∧ □ (q → p)
def seen (F : ι → Prop → D σ) (a : ι) (x : σ) :=
  ∃ p, allowed A r J a p ∧ F a p x
theorem recur (F : ι → Prop → D σ) (w : palette A r J T E F)
    (c : covers A r J) (m : ∀ a, A a → small J (seen A r J F a)) : repeated A r J F := by
  intro a h
  em_cases z : ∃ x, returns A r J F a x
  · exact z
  · let R := fun x p => ¬∃ q, allowed A r J a q ∧ □ (q → p) ∧ F a q x
    have n : ∀ x, seen A r J F a x → ∃ p, J p ∧ R x p := by
      intro x _
      em_cases k : ∃ p, J p ∧ R x p
      · exact k
      · apply False.elim
        apply z
        refine ⟨x,?_⟩
        intro p j
        em_cases t : ∃ q, allowed A r J a q ∧ □ (q → p) ∧ F a q x
        · exact t
        · exact False.elim (k ⟨p,j,t⟩)
    obtain ⟨q,j,e⟩ := m a h R n
    obtain ⟨t,l,d⟩ := c a q h j
    obtain ⟨x,y,_⟩ := (w.1 _ _ l).1
    obtain ⟨p,f,_,i⟩ := e x ⟨t,l,y⟩
    have u : □ (t → p) := modal_K _ _ (modal_K _ _ (nec% (show
      (t → q) → (q → p) → t → p from fun g k a => k (g a))) d) i
    exact False.elim (f ⟨t,l,u,y⟩)

def uncovered := ∀ V : D σ, ordered V → ∃ x, T x ∧ ∀ y, V y → ¬E x y
theorem miss (o : ordered A) (j : ordered J) (t : uncovered T E) : misses A J T E := by
  intro F h
  let V := fun x => ∃ a p, A a ∧ J p ∧ F a p x
  have v : ordered V := orderRange A J V F o j ⟨fun _ w => w,h⟩
  obtain ⟨x,k,l⟩ := t V v
  exact ⟨x,k,fun a p y g d u => l y ⟨a,p,g,d,u⟩⟩
theorem colSmall (F : ι → Prop → D σ) (w : palette A r J T E F) (j : ordered J)
    (m : ∀ V, (∀ x, V x → T x) → ordered V → small J V) (a : ι) :
    small J (seen A r J F a) := by
  apply m
  · rintro x ⟨p,h,k⟩
    exact (w.1 _ _ h).2 _ k
  · apply orderRange J J _ (fun p _ x => allowed A r J a p ∧ F a p x) j j
    constructor
    · rintro x ⟨p,h,k⟩
      exact ⟨p,p,h.2.1,h.2.1,h,k⟩
    · intro p _ x y _ _ h k
      obtain ⟨_,_,d⟩ := (w.1 _ _ h.1).1
      exact (d _ h.2).trans (d _ k.2).symm
theorem along (rc : RC σ) (o : ordered A) (j : ordered J) (u : ∃ p, J p)
    (c : covers A r J) (t : uncovered T E)
    (m : ∀ V, (∀ x, V x → T x) → ordered V → small J V) :
    ∃ H, copy A r T E H := by
  obtain ⟨F,w⟩ := color A r J T E rc (miss A J T E o j t)
  exact recover A r J T E F w (recur A r J T E F w c
    (fun a _ => colSmall A r J T E F w j m a)) u rc
#classicism_check serial available color recover recur miss colSmall along
#classicism_types serial available color recover recur miss colSmall along
end Classicism.RecColors
