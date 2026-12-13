import MaskBasis
import SetChoices
namespace Classicism.Support
open Switches MaskTest LocalMask MaskBasis FutureRec
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
def nilSet (_ : σ) := False
def small (T : D σ) (g : Prop) (V : D σ) := □ (∀ x, V x → T x ∧ g)
def inField (T : D σ) (V : D σ) := □ (∀ x, V x → T x)
def listOn (T : D σ) (F : Table σ) (B : D σ → Prop) :=
  ∀ V, B V → ∃ x, T x ∧ F x V ∧ ∀ W, F x W → V = W
variable (T : D σ) (g : Prop) (a : σ) (X : D σ) (p q : Prop)
def missed (V : D σ) := small T g V ∧ coex V nilSet
theorem empty : missed T g nilSet :=
  ⟨nec% (show ∀ x, nilSet x → T x ∧ g from fun _ h => False.elim h),fun _ => Iff.rfl⟩
theorem closure (k : inField T X) : inField T (showAt g nilSet a X) := by
  have f : (∀ x, X x → T x) → ∀ x, showAt g nilSet a X x → T x := by
    rintro h x (u|⟨_,d|d⟩)
    · exact False.elim u.2
    · exact h x d.2
    · exact False.elim d.2
  exact modal_K _ _ (nec% f) k
theorem narrow (k : inField T X) (l : □ (p → g ∧ T a)) :
    small T g (encode nilSet a (mix (g ∧ T a) X nilSet) p q) := by
  have f : (∀ x, X x → T x) → (p → g ∧ T a) →
      ∀ x, encode nilSet a (mix (g ∧ T a) X nilSet) p q x → T x ∧ g := by
    rintro h r x (⟨i,j⟩|⟨_,d|⟨_,m|m⟩⟩)
    · subst x
      have d : testAt p q := by
        em_cases z : testAt p q
        · exact z
        · exact False.elim (j ⟨fun w => False.elim (z w),fun w => False.elim w⟩)
      exact ⟨(r d.1).2,(r d.1).1⟩
    · exact False.elim d.2
    · exact ⟨h x m.2,m.1.1⟩
    · exact False.elim m.2
  exact modal_K _ _ (modal_K _ _ (nec% f) k) l
theorem agrees (k : inField T X) (V W : D σ → Prop)
    (h : ∀ Z, missed T g Z → Z ≠ nilSet → (V Z ↔ W Z)) :
    readAt (g ∧ T a) nilSet a V X → readAt (g ∧ T a) nilSet a W X := by
  rintro ⟨r,u,d,s⟩
  exact ⟨r,u,d,fun j v l => (h _ ⟨narrow T g a X r j k d,
    today nilSet a (mix (g ∧ T a) X nilSet) r j v⟩
    (away nilSet a (mix (g ∧ T a) X nilSet) r j l)).mp (s j v l)⟩

variable (F : Table σ)
def selected (W : D σ → Prop) (x : σ) := T x ∧ pre F W x
def imageOn (Z Y : D σ) := ∃ x, T x ∧ Z x ∧ F x Y
theorem enoughLabels (u : g) (j : T a) (k : listOn T F (missed T g))
    (l : ∀ W, F a W → W = nilSet) (W : D σ → Prop) :
    ∃ Z, inField T Z ∧ showAt (g ∧ T a) nilSet a Z = Z ∧
      ∀ V, missed T g V → V ≠ nilSet → (imageOn T F Z V ↔ W V) := by
  let Y := selected T F W
  have w : inField T Y := nec% (show ∀ x, selected T F W x → T x from fun _ h => h.1)
  refine ⟨showAt (g ∧ T a) nilSet a Y,closure T _ a Y w,project _ nilSet a _,?_⟩
  intro V m d
  have b : ∀ x, F x V → x ≠ a := fun x h i => d (l V (i ▸ h))
  have t : ∀ x, F x V → (showAt (g ∧ T a) nilSet a Y x ↔ Y x) :=
    fun x h => (offMark nilSet a _ x (b x h)).trans (Switches.same _ Y nilSet ⟨u,j⟩ x)
  constructor
  · rintro ⟨x,_,v,i⟩
    exact ((t x i).mp v).2 V i
  · intro h
    obtain ⟨x,r,v,i⟩ := k V m
    exact ⟨x,r,(t x v).mpr ⟨r,fun P o => i P o ▸ h⟩,v⟩
theorem noLabels (n : ¬vicinity) (u : g) : ¬listOn T F (missed T g) := by
  intro k
  obtain ⟨b,j,_,l⟩ := k _ (empty T g)
  let J := fun Z => ¬readAt (g ∧ T b) nilSet b (imageOn T F Z) Z
  obtain ⟨Z,w,r,d⟩ := enoughLabels T g b F u j k (fun W h => (l W h).symm)
    (sample nilSet b J)
  have f := decode _ nilSet b Z n (And.intro u j) J
  rw [r] at f
  have s : readAt (g ∧ T b) nilSet b (imageOn T F Z) Z →
      readAt (g ∧ T b) nilSet b (sample nilSet b J) Z :=
    agrees T g b Z w _ _ d
  have t : readAt (g ∧ T b) nilSet b (sample nilSet b J) Z →
      readAt (g ∧ T b) nilSet b (imageOn T F Z) Z :=
    agrees T g b Z w _ _ (fun V m h => (d V m h).symm)
  have v : J Z := fun i => f.mp (s i) i
  exact v (t (f.mpr v))

variable (I : σ → Prop → σ → Prop)
def room := ∀ b x, T x → ∃ i, T i ∧ I i b x ∧ ∀ c y, I i c y → b = c ∧ x = y
def query (b : Prop) (H : Table σ) := listOn T H (small T (g ∧ ¬b))
variable (K : (Table σ → Prop) → Table σ → Prop)
def collect (i : σ) (Y : D σ) :=
  ∃ b x H, I i b x ∧ K (query T g b) H ∧ H x Y
theorem compress (V : D σ) (v : missed T g V) :
    ∃ b : Prop, b ∧ small T (g ∧ ¬b) V := by
  have f : (∀ x, V x → T x ∧ g) → ∀ x, V x → T x ∧ g ∧ ¬ (∀ z, ¬V z) :=
    fun h x k => ⟨(h x k).1,(h x k).2,fun j => j x k⟩
  exact ⟨∀ z, ¬V z,fun z h => (v.2 z).mp h,modal_K _ _ (nec% f) v.1⟩
theorem combineAll (e : room T I) (s : Selector K)
    (w : ∀ b : Prop, b → ∃ H, query T g b H) :
    listOn T (collect T g I K) (missed T g) := by
  intro Y v
  obtain ⟨b,t,r⟩ := compress T g Y v
  obtain ⟨H,f,h,l⟩ := s (query T g b) (w b t)
  obtain ⟨x,m,d,y⟩ := f Y r
  obtain ⟨i,c,a,j⟩ := e b x m
  refine ⟨i,c,⟨b,x,H,a,h,d⟩,?_⟩
  rintro Z ⟨b',x',G,o,u,z⟩
  obtain ⟨m',n⟩ := j b' x' o
  subst b'
  subst x'
  rw [l G u] at z
  exact y Z z
def large (r : Prop) := ¬ ∃ H, listOn T H (small T r)
theorem split (n : ¬vicinity) (u : g) (e : room T I) (rc : RC (Table σ)) :
    ∃ b : Prop, b ∧ large T (g ∧ ¬b) := by
  obtain ⟨L,t⟩ := hasSelector rc
  em_cases h : ∃ b : Prop, b ∧ large T (g ∧ ¬b)
  · exact h
  · apply False.elim
    apply noLabels T g (collect T g I L) n u
    apply combineAll T g I L e t
    intro r v
    em_cases k : ∃ H, query T g r H
    · exact k
    · exact False.elim (h ⟨r,v,k⟩)

#classicism_check empty closure narrow agrees enoughLabels noLabels compress combineAll split
#classicism_types empty closure narrow agrees enoughLabels noLabels compress combineAll split
end Classicism.Support
