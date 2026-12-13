import Simultaneous
import Blocks
namespace Classicism.StageLabels
open PersistentChain Simultaneous
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (g : Prop) (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)

def label (a : Stage σ) (x : σ) := chain g a ∧ extra R g K (part R K a) x
def field (x : σ) := ∃ a, label g R K a x
def before (x y : σ) := ∃ a b, label g R K a x ∧ label g R K b y ∧ lt a b

theorem existsLabel (u : g) (e : equivR R) (k : chooses R K) (n : ¬TCFor R)
    (a : Stage σ) (ha : chain g a) : ∃ x, label g R K a x := by
  obtain ⟨x,v,d,w⟩ := k (part R K a)
  rcases w with f|m
  · have p := (partOk R K g _ (member g ha)).1
    apply False.elim
    apply n
    refine ⟨part R K a,?_⟩
    intro z
    obtain ⟨y,b,s⟩ := f z
    have t := (s y).mp (e.1 y)
    refine ⟨y,t,b,?_⟩
    rintro w ⟨wz,aw⟩
    have r := e.2.2 y z w (e.2.1 _ _ t) wz
    exact p y w b aw (fun i => ⟨e.2.2 _ _ _ (e.2.1 _ _ r),e.2.2 _ _ _ r⟩)
  · exact ⟨x,ha,u,v,d,m⟩

theorem oneLabel {a : Stage σ} {x y : σ}
    (p : label g R K a x) (q : label g R K a y) : x = y :=
  q.2.2.2.1 x p.2.2.1

theorem enters {a b : Stage σ} {x : σ} (p : label g R K a x)
    (q : chain g b) (h : lt a b) : part R K b x :=
  box_elim (advanceBelow g p.1 q h) (tag R K x)
    ((restrictStep R K g a x).mpr (Or.inr p.2))

theorem absent {a : Stage σ} {x : σ} (p : label g R K a x) : ¬part R K a x :=
  fun v => p.2.2.2.2 ⟨x,v,fun _ => Iff.rfl⟩

theorem cmp {a b : Stage σ} (p : chain g a) (q : chain g b) :
    a = b ∨ lt a b ∨ lt b a := by
  rcases linearM _ _ (steps g) p q with h|h
  · em_cases v : le b a
    · exact Or.inl (anti h v)
    · exact Or.inr (Or.inl ⟨h,v⟩)
  · em_cases v : le a b
    · exact Or.inl (anti v h)
    · exact Or.inr (Or.inr ⟨h,v⟩)

theorem oneStage {a b : Stage σ} {x : σ} (p : label g R K a x)
    (q : label g R K b x) : a = b := by
  rcases cmp g p.1 q.1 with h|h|h
  · exact h
  · exact False.elim (absent g R K q (enters g R K p q.1 h))
  · exact False.elim (absent g R K p (enters g R K q p.1 h))

theorem separates (u : g) (e : equivR R) (k : chooses R K) (n : ¬TCFor R)
    {a b : Stage σ} (p : chain g a) (q : chain g b)
    (w : ∀ x, part R K a x ↔ part R K b x) : a = b := by
  rcases cmp g p q with h|h|h
  · exact h
  · obtain ⟨x,t⟩ := existsLabel g R K u e k n a p
    exact False.elim (absent g R K t ((w x).mpr (enters g R K t q h)))
  · obtain ⟨x,t⟩ := existsLabel g R K u e k n b q
    exact False.elim (absent g R K t ((w x).mp (enters g R K t p h)))
theorem transversalPart (e : equivR R) {x y : σ}
    (p : field g R K x) (q : field g R K y) (r : R x y) : x = y := by
  obtain ⟨a,v⟩ := p
  obtain ⟨b,w⟩ := q
  have s : Q R x y := fun i => ⟨e.2.2 _ _ _ (e.2.1 _ _ r),e.2.2 _ _ _ r⟩
  rcases cmp g v.1 w.1 with h|h|h
  · subst b
    exact oneLabel g R K v w
  · exact False.elim (w.2.2.2.2 ⟨x,enters g R K v w.1 h,s⟩)
  · exact False.elim (v.2.2.2.2 ⟨y,enters g R K w v.1 h,fun i => (s i).symm⟩)

theorem reflects {a b : Stage σ} {x y : σ}
    (p : label g R K a x) (q : label g R K b y) :
    before g R K x y ↔ lt a b := by
  constructor
  · rintro ⟨c,d,u,v,h⟩
    rw [oneStage g R K p u,oneStage g R K q v]
    exact h
  · exact fun t => ⟨a,b,p,q,t⟩

theorem asymmetric : Blocks.Asym (before g R K) (field g R K) := by
  rintro x y ⟨a,p⟩ ⟨b,q⟩ h w
  exact ((reflects g R K p q).mp h).2 ((reflects g R K q p).mp w).1

theorem transitive {x y z : σ} (h : before g R K x y) (w : before g R K y z) :
    before g R K x z := by
  obtain ⟨a,b,p,q,t⟩ := h
  obtain ⟨c,d,u,v,s⟩ := w
  have r := oneStage g R K q u
  subst c
  exact ⟨a,d,p,v,trans t.1 s.1,fun l => t.2 (trans s.1 l)⟩

theorem minima : Blocks.Minima (before g R K) (field g R K) := by
  rintro P ⟨x,⟨a,h⟩,w⟩
  let Y := fun b => ∃ z, label g R K b z ∧ P z
  obtain ⟨b,⟨y,p,t⟩,m⟩ := woM _ _ (steps g) Y
    (fun _ k => k.elim fun _ j => j.1.1) a ⟨x,h,w⟩
  refine ⟨y,⟨b,p⟩,t,?_⟩
  rintro z ⟨c,q⟩ u
  have l := m c ⟨z,q,u⟩
  em_cases i : le c b
  · have e := anti l i
    subst c
    exact Or.inl (oneLabel g R K p q)
  · exact Or.inr ⟨b,c,p,q,l,i⟩
#classicism_check existsLabel oneLabel enters absent cmp oneStage separates transversalPart reflects asymmetric transitive minima
#classicism_types existsLabel oneLabel enters absent cmp oneStage separates transversalPart reflects asymmetric transitive minima
end Classicism.StageLabels
