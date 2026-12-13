import Protection
import AmbientGap
namespace Classicism.PatchJoin
open FinHist Protected PersistentChain AmbientGap FutureRec
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (R : σ → Pred σ) (G : Patch σ) (g : Prop)
def part (x : σ) (p : Prop) : Pred σ := fun z => g ∧ p ∧ R x z
def pieces (x : σ) (P : Pred σ) := ∃ y p, R x y ∧ G y p ∧ p ∧ P = part R g y p
def localize (c : Prop) (Z : Pred (Pred σ)) (P : Pred σ) :=
  ∃ Y, Z Y ∧ P = fun z => c ∧ Y z
def matchRow (x : σ) (p : Prop) : Pred σ := fun z => g ∧ (p → R x z)
def glued (x : σ) (P : Pred σ) := ambient (pieces R G g x) P
theorem sameJoin (x : σ) (S T : Pred σ) (a : glued R G g x S) (b : glued R G g x T) :
    S = T := anti (a.2 T b.1) (b.2 S a.1)
theorem pass (e : equivR R) (x y : σ) (h : R x y) (P : Pred σ) (a : pieces R G g y P) :
    pieces R G g x P := by
  obtain ⟨w,p,u,v,d,k⟩ := a
  exact ⟨w,p,e.2.2 _ _ _ h u,v,d,k⟩
theorem stable (e : equivR R) (x y : σ) (h : R x y) (P : Pred σ) (a : glued R G g x P) :
    glued R G g y P := by
  refine ⟨fun Y b => a.1 Y (pass R G g e x y h Y b),?_⟩
  exact fun Y u => a.2 Y (fun Z d => u Z (pass R G g e y x (e.2.1 _ _ h) Z d))
theorem upper (k : coherent R G) (x : σ) (p : Prop) (d : G x p) (t : p)
    (P : Pred σ) (a : pieces R G g x P) : le P (matchRow R g x p) := by
  obtain ⟨y,q,r,v,w,rfl⟩ := a
  exact modal_K _ _ (nec% (show (p ∧ q → Q R x y) →
    sub (part R g y q) (matchRow R g x p) from fun u z l =>
      ⟨l.1,fun h => (u ⟨h,l.2.1⟩ z).mpr l.2.2⟩)) (k x y r p q d t v w)
theorem agrees (e : equivR R) (k : coherent R G) (r : total G) (h : g)
    (x : σ) (S : Pred σ) (a : glued R G g x S) : ∀ z, S z ↔ R x z := by
  obtain ⟨p,d,t⟩ := r x
  have l := a.1 _ ⟨x,p,e.1 x,d,t,rfl⟩
  have u := a.2 _ (upper R G g k x p d t)
  exact fun z => ⟨fun v => (box_elim u z v).2 t,fun v => box_elim l z ⟨h,t,v⟩⟩
def selected (K : Pred σ → Pred σ) (y : σ) :=
  ∃ x P, glued R G g x P ∧ P y ∧ K P y
theorem enough (e : equivR R) (k : coherent R G) (r : total G) (h : g) (rc : RC σ)
    (c : ∀ x, ∃ S, glued R G g x S) : TCFor R := by
  obtain ⟨K,u⟩ := hasSelector rc
  refine ⟨selected R G g K,?_⟩
  intro x
  obtain ⟨P,a⟩ := c x
  have v := agrees R G g e k r h x P a
  obtain ⟨y,d,t,m⟩ := u P ⟨x,(v x).mpr (e.1 x)⟩
  refine ⟨y,(v y).mp d,⟨x,P,a,d,t⟩,?_⟩
  rintro z ⟨b,w,S,l,j,f⟩
  have wz := (agrees R G g e k r h w S l z).mp j
  have xw := e.2.2 x z w b (e.2.1 _ _ wz)
  have ps := sameJoin R G g w P S (stable R G g e x w xw P a) l
  subst S
  exact (m z f).symm

def remainder (x : σ) (p : Prop) := localize (g ∧ ¬p) (pieces R G g x)
theorem localUpper (k : coherent R G) (x : σ) (p : Prop) (d : G x p) (t : p)
    (P S : Pred σ) (a : pieces R G g x P)
    (b : le (fun z => (g ∧ ¬p) ∧ P z) S) :
    le P (fun z => part R g x p z ∨ S z) := by
  have u : sub P (matchRow R g x p) → sub (fun z => (g ∧ ¬p) ∧ P z) S →
      sub P (fun z => part R g x p z ∨ S z) := by
    intro h i z w
    em_cases q : p
    · exact Or.inl ⟨(h z w).1,q,(h z w).2 q⟩
    · exact Or.inr (i z ⟨⟨(h z w).1,q⟩,w⟩)
  exact modal_K _ _ (modal_K _ _ (nec% u) (upper R G g k x p d t P a)) b
theorem restore (e : equivR R) (k : coherent R G) (x : σ) (p : Prop) (d : G x p) (t : p)
    (S : Pred σ) (l : ambient (remainder R G g x p) S) :
    glued R G g x (fun z => part R g x p z ∨ S z) := by
  refine ⟨fun P a => localUpper R G g k x p d t P S a (l.1 _ ⟨P,a,rfl⟩),?_⟩
  intro U a
  have h := a _ ⟨x,p,e.1 x,d,t,rfl⟩
  have j : le S U := by
    apply l.2
    rintro P ⟨Y,b,rfl⟩
    exact modal_K _ _ (nec% (show sub Y U → sub (fun z => (g ∧ ¬p) ∧ Y z) U from
      fun v z w => v z w.2)) (a Y b)
  exact modal_K _ _ (modal_K _ _ (nec% (show sub (part R g x p) U → sub S U →
    sub (fun z => part R g x p z ∨ S z) U from fun i m z w =>
      w.elim (i z) (m z))) h) j
theorem obstruction (e : equivR R) (k : coherent R G) (r : total G) (h : g) (rc : RC σ)
    (f : ¬TCFor R) : ∃ x, ∀ y, R x y → ∀ p, G y p → p →
      ¬∃ S, ambient (remainder R G g y p) S := by
  em_cases a : ∃ x, ¬∃ S, glued R G g x S
  · obtain ⟨x,t⟩ := a
    refine ⟨x,?_⟩
    rintro y u p d v ⟨S,l⟩
    exact t ⟨_,stable R G g e y x (e.2.1 _ _ u) _ (restore R G g e k y p d v S l)⟩
  apply False.elim
  apply f
  apply enough R G g e k r h rc
  intro x
  em_cases b : ∃ S, glued R G g x S
  · exact b
  exact False.elim (a ⟨x,b⟩)

#classicism_check sameJoin pass stable upper agrees enough localUpper restore obstruction
#classicism_types sameJoin pass stable upper agrees enough localUpper restore obstruction
end Classicism.PatchJoin
