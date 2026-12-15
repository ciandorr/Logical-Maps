import OrderReach
import OrderedCovers
namespace Classicism.CodeFilters
open FutureRec FinHist LexOrder OrderReach
set_option linter.unusedSectionVars false
variable {σ τ ι : Type} [Ty σ] [Ty τ] [Ty ι]
abbrev Rule (σ : Type) := Pred σ → Pred σ
variable (H : Pred σ) (r : σ → Pred σ)
def within (D : Pred σ) := ordered D ∧ ∀ z, D z → H z
def rule (F : Rule σ) := ∀ D, within H D → Row (F D) ∧ ∀ y, F D y → H y
def bounded (A : Pred ι) := ∀ R : ι → Pred σ,
    (∀ i, A i → Row (R i) ∧ ∀ z, R i z → H z) →
    ∃ x, H x ∧ ∀ i z, A i → R i z → r z x
def extend (D E : Pred σ) := ∀ z, D z → E z
def runs (F : Rule σ) (x : σ) (S : Pred (Pred σ)) :=
  (∃ D, S D) ∧
  (∀ D, S D → within H D ∧ (∀ z, D z → r z x) ∧ (∀ y, F D y → r y x)) ∧
  (∀ D, S D → ∀ z, H z → r z x →
      ∃ E, S E ∧ extend D E ∧ ∃ i, E i ∧ twin r z i)
def reached (F : Rule σ) (x : σ) := ∃ S, runs H r F x S
def pos (A : Pred τ) (R : τ → Pred σ) :=
  ∀ F, rule H F → ∃ a x, A a ∧ R a x ∧ H x ∧ reached H r F x
def trans := ∀ a b c, H a → H b → H c → r a b → r b c → r a c
theorem one {X : Type} [Ty X] (rc : RC σ) (P : X → Pred σ) :
    ∃ R : X → Pred σ, ∀ i, (∃ x, P i x) → Row (R i) ∧ ∀ y, R i y → P i y := by
  obtain ⟨K,k⟩ := hasSelector rc
  refine ⟨fun i y => P i y ∧ K (P i) y,?_⟩
  intro i h
  obtain ⟨u,m,j,q⟩ := k (P i) h
  exact ⟨⟨u,⟨m,j⟩,fun y a => q y a.2⟩,fun y a => a.1⟩
theorem combine (rc : RC σ) (P : Rule σ)
    (h : ∀ D, within H D → ∃ x, H x ∧ P D x) :
    ∃ F, rule H F ∧ ∀ D, within H D → ∀ x, F D x → P D x := by
  obtain ⟨F,c⟩ := one rc (fun D x => H x ∧ P D x)
  exact ⟨F,fun D d => ⟨(c D (h D d)).1,fun y v => ((c D (h D d)).2 y v).1⟩,
    fun D d y v => ((c D (h D d)).2 y v).2⟩
theorem down (t : trans H r) (F G : Rule σ) (h : rule H F) (g : rule H G)
    (x : σ) (v : H x)
    (m : ∀ D, within H D → ∀ a b, F D a → G D b → r a b)
    (u : reached H r G x) : reached H r F x := by
  obtain ⟨S,k,j,z⟩ := u
  refine ⟨S,k,?_,z⟩
  intro D i
  obtain ⟨d,f,l⟩ := j D i
  refine ⟨d,f,?_⟩
  intro a b
  obtain ⟨w,c,_⟩ := (g D d).1
  exact t _ _ _ ((h D d).2 _ b) ((g D d).2 _ c) v (m D d a w b c) (l w c)
theorem tail (t : trans H r) (F G : Rule σ) (h : rule H F) (g : rule H G)
    (x : σ) (v : H x) (S : Pred (Pred σ)) (u : runs H r G x S)
    (i : σ) (b : ∃ D, S D ∧ D i)
    (m : ∀ D, within H D → D i → ∀ a b, F D a → G D b → r a b) :
    reached H r F x := by
  let T := fun D => S D ∧ D i
  refine ⟨T,b,?_,?_⟩
  · intro D j
    obtain ⟨d,f,l⟩ := u.2.1 D j.1
    refine ⟨d,f,?_⟩
    intro a e
    obtain ⟨w,c,_⟩ := (g D d).1
    exact t _ _ _ ((h D d).2 _ e) ((g D d).2 _ c) v (m D d j.2 a w e c) (l w c)
  · intro D a z l p
    obtain ⟨E,w,k,n⟩ := u.2.2 D a.1 z l p
    exact ⟨E,⟨w,k _ a.2⟩,k,n⟩
def misses (A : Pred τ) (R : τ → Pred σ) (F : Rule σ) :=
  rule H F ∧ ∀ a x, A a → R a x → H x → ¬reached H r F x
theorem avoids (A : Pred τ) (R : τ → Pred σ) (n : ¬pos H r A R) :
    ∃ F, misses H r A R F := by
  em_cases q : ∃ F, misses H r A R F
  · exact q
  · apply False.elim
    apply n
    intro F h
    em_cases e : ∃ a x, A a ∧ R a x ∧ H x ∧ reached H r F x
    · exact e
    · exact False.elim (q ⟨F,h,fun a x i j k w => e ⟨a,x,i,j,k,w⟩⟩)
def evaluate (K : ι → Pred (Rule σ)) (D : Pred σ) (i : ι) (y : σ) :=
  ∃ F, K i F ∧ F D y
theorem value {K : ι → Pred (Rule σ)} {D : Pred σ} (d : within H D)
    (i : ι) (h : Row (K i)) (q : ∀ F, K i F → rule H F) :
    Row (evaluate K D i) ∧ ∀ z, evaluate K D i z → H z := by
  obtain ⟨F,m,l⟩ := h
  obtain ⟨y,t,b⟩ := (q F m D d).1
  refine ⟨⟨y,⟨F,m,t⟩,?_⟩,?_⟩
  · rintro z ⟨G,k,a⟩
    rw [l G k] at a
    exact b z a
  · rintro z ⟨G,k,a⟩
    exact (q G k D d).2 z a
theorem partition (t : trans H r) (rc : RC σ) (u : RC (Rule σ))
    (A : Pred τ) (R : τ → Pred σ) (p : pos H r A R)
    (I : Pred ι) (J : ι → Pred τ) (b : bounded H r I)
    (c : ∀ a, A a → ∃ i, I i ∧ J i a) :
    ∃ i, I i ∧ pos H r (fun a => A a ∧ J i a) R := by
  em_cases h : ∃ i, I i ∧ pos H r (fun a => A a ∧ J i a) R
  · exact h
  · have l := fun i (v : I i) => avoids H r (fun a => A a ∧ J i a) R
      (fun e => h ⟨i,v,e⟩)
    obtain ⟨K,sel⟩ := one u (fun i => misses H r (fun a => A a ∧ J i a) R)
    let P := fun D y => ∀ i z, I i → evaluate K D i z → r z y
    have m : ∀ D, within H D → ∃ y, H y ∧ P D y := by
      intro D d
      apply b (evaluate K D)
      intro i v
      have s := sel i (l i v)
      exact value H d i s.1 (fun F q => (s.2 F q).1)
    obtain ⟨G,g,w⟩ := combine H rc P m
    obtain ⟨a,x,v,j,y,z⟩ := p G g
    obtain ⟨i,k,n⟩ := c a v
    have s := sel i (l i k)
    obtain ⟨F,f,_⟩ := s.1
    have e := s.2 F f
    apply False.elim
    apply e.2 a x ⟨v,n⟩ j y
    exact down H r t F G e.1 g x y
      (fun D d v' y' l' k' => w D d y' k' i v' k ⟨F,f,l'⟩) z
def short := ∀ D : Pred σ, ordered D → bounded H r D
def piece (A : Pred τ) (U : τ → Pred σ) (i : σ) (a : τ) :=
  A a ∧ ∃ z, U a z ∧ twin r z i
theorem pressing (t : trans H r) (rc : RC σ) (u : RC (Rule σ)) (b : short H r)
    (A : Pred τ) (R : τ → Pred σ) (p : pos H r A R)
    (U : τ → Pred σ)
    (l : ∀ a x, A a → R a x → H x → ∃ z, H z ∧ U a z ∧ r z x) :
    ∃ i, H i ∧ pos H r (piece r A U i) R := by
  em_cases h : ∃ i, H i ∧ pos H r (piece r A U i) R
  · exact h
  · have c := fun i (v : H i) => avoids H r (piece r A U i) R (fun e => h ⟨i,v,e⟩)
    obtain ⟨K,sel⟩ := one u (fun i => misses H r (piece r A U i) R)
    let P := fun D y => ∀ i z, D i → evaluate K D i z → r z y
    have m : ∀ D, within H D → ∃ y, H y ∧ P D y := by
      intro D d
      apply b D d.1 (evaluate K D)
      intro i v
      have s := sel i (c i (d.2 i v))
      exact value H d i s.1 (fun F q => (s.2 F q).1)
    obtain ⟨G,g,w⟩ := combine H rc P m
    obtain ⟨a,x,v,j,y,S,k⟩ := p G g
    obtain ⟨z,d,n,o⟩ := l a x v j y
    obtain ⟨D,dd⟩ := k.1
    obtain ⟨E,ee,_,i,e,f⟩ := k.2.2 D dd z d o
    have s := sel i (c i ((k.2.1 E ee).1.2 i e))
    obtain ⟨F,z',_⟩ := s.1
    have q := s.2 F z'
    apply False.elim
    apply q.2 a x ⟨v,z,n,f⟩ j y
    exact tail H r t F G q.1 g x y S k i ⟨E,ee,e⟩
      (fun B b' m' v' y' l' k' => w B b' y' k' i v' m' ⟨F,z',l'⟩)
theorem meetRule (t : trans H r) (rc : RC σ)
    (A : Pred τ) (R : τ → Pred σ) (p : pos H r A R)
    (F : Rule σ) (f : rule H F)
    (b : ∀ x y, H x → H y → ∃ z, H z ∧ r x z ∧ r y z) :
    pos H r (fun a => A a ∧ ∃ x, R a x ∧ H x ∧ reached H r F x) R := by
  intro G g
  let P := fun D y => (∀ i, F D i → r i y) ∧ (∀ i, G D i → r i y)
  have l : ∀ D, within H D → ∃ y, H y ∧ P D y := by
    intro D d
    obtain ⟨x,i,z⟩ := (f D d).1
    obtain ⟨y,j,w⟩ := (g D d).1
    obtain ⟨q,v,a,l⟩ := b x y ((f D d).2 x i) ((g D d).2 y j)
    exact ⟨q,v,fun t k => (z t k).symm ▸ a,fun t k => (w t k).symm ▸ l⟩
  obtain ⟨K,k,m⟩ := combine H rc P l
  obtain ⟨a,x,v,j,y,z⟩ := p K k
  have h := down H r t F K f k x y (fun D d i w u' v' => (m D d w v').1 i u') z
  have n := down H r t G K g k x y (fun D d i w u' v' => (m D d w v').2 i u') z
  exact ⟨a,x,⟨v,x,j,y,h⟩,j,y,n⟩
#classicism_check one combine down tail avoids value partition pressing meetRule
#classicism_types one combine down tail avoids value partition pressing meetRule
end Classicism.CodeFilters
