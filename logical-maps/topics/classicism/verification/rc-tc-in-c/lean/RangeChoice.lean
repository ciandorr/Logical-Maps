import ParityGuard
namespace Classicism.RangeChoice
open FutureRec Blocks MaskTest LexOrder PersistentChain CurrentRec CoverLift
open ProfileCell FragmentLabels PathColor SetChoices
set_option linter.unusedSectionVars false
variable {σ ι β γ : Type} [Ty σ] [Ty ι] [Ty β] [Ty γ]
variable (E : σ → D σ) (T : D σ) (I : D ι) (B : D β)
    (F : σ → D β) (G : γ → ι → D β)
def faithful := ∀ x y, T x → T y → E x y → same B (F x) (F y) → x = y
def displays (c : γ) (P : D β) := ∃ i, I i ∧ same B (G c i) P
def rangeEq (c d : γ) := ∀ P, displays I B G c P ↔ displays I B G d P
theorem equivalence : equivR (rangeEq I B G) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ h P => (h P).symm,fun _ _ _ h k P => (h P).trans (k P)⟩
def exactSet (x : σ) (c : γ) :=
    ∀ P, displays I B G c P ↔ ∃ y, T y ∧ E x y ∧ same B (F y) P
def universal := ∀ H : ι → D β, ∃ c, ∀ i, I i → same B (G c i) (H i)
def line (x : σ) (L : σ → D ι) (i : ι) (y : σ) :=
    T y ∧ E x y ∧ L y i
def entry (x : σ) (L : σ → D ι) (i : ι) (b : β) :=
    (∃ y, line E T x L i y ∧ F y b) ∨ ((¬∃ y, line E T x L i y) ∧ F x b)
theorem readAt (x : σ) (L : σ → D ι)
    (h : index I (fun z => T z ∧ E x z) L) (i : ι) (y : σ)
    (p : line E T x L i y) : same B (entry E T F x L i) (F y) := by
  intro b _
  constructor
  · rintro (⟨z,⟨u,v,w⟩,d⟩|⟨n,_⟩)
    · exact h.2 z y i ⟨u,v⟩ ⟨p.1,p.2.1⟩ w p.2.2 ▸ d
    · exact False.elim (n ⟨y,p⟩)
  · exact fun d => Or.inl ⟨y,p,d⟩
theorem code (e : equivR E) (m : size I E T) (g : universal I B G)
    (x : σ) (a : T x) : ∃ c, exactSet E T I B F G x c := by
  obtain ⟨L,h⟩ := m x a
  obtain ⟨c,l⟩ := g (entry E T F x L)
  refine ⟨c,?_⟩
  intro P
  constructor
  · rintro ⟨i,t,f⟩
    em_cases u : ∃ y, line E T x L i y
    · obtain ⟨y,p⟩ := u
      refine ⟨y,p.1,p.2.1,?_⟩
      intro b d
      exact (readAt E T I B F x L h i y p b d).symm.trans
        ((l i t b d).symm.trans (f b d))
    · refine ⟨x,a,e.1 x,?_⟩
      intro b d
      have z : entry E T F x L i b ↔ F x b :=
        ⟨fun r => r.elim (fun w => w.elim fun z q => False.elim (u ⟨z,q.1⟩)) And.right,
          fun r => Or.inr ⟨u,r⟩⟩
      exact z.symm.trans ((l i t b d).symm.trans (f b d))
  · rintro ⟨y,t,w,p⟩
    obtain ⟨i,d,j,_⟩ := h.1 y ⟨t,w⟩
    refine ⟨i,d,?_⟩
    intro b r
    exact (l i d b r).trans ((readAt E T I B F x L h i y ⟨t,w,j⟩ b r).trans (p b r))

theorem move (e : equivR E) (x y : σ) (c : γ)
    (h : exactSet E T I B F G x c) (v : E x y) : exactSet E T I B F G y c := by
  intro P
  apply Iff.trans (h P)
  constructor
  · rintro ⟨z,u,r,d⟩
    exact ⟨z,u,e.2.2 _ _ _ (e.2.1 _ _ v) r,d⟩
  · rintro ⟨z,u,r,d⟩
    exact ⟨z,u,e.2.2 _ _ _ v r,d⟩
variable (H : D γ) (i : ι)
def out (x : σ) := T x ∧ ∃ c, H c ∧ exactSet E T I B F G x c ∧ same B (F x) (G c i)
theorem byRange (e : equivR E) (m : size I E T) (g : universal I B G)
    (f : faithful E T B F) (a : I i) (t : TCFor (rangeEq I B G)) :
    doable E T := by
  obtain ⟨Y,h⟩ := t
  refine ⟨out E T I B F G Y i,?_,?_⟩
  · rintro x y ⟨b,c,u,r,p⟩ ⟨d,j,v,s,k⟩ z
    have q : rangeEq I B G c j := fun P =>
      (move E T I B F G e x y c r z P).trans (s P).symm
    obtain ⟨w,_,_,l⟩ := h c
    have x' := (l c ⟨(equivalence I B G).1 c,u⟩).symm.trans (l j ⟨q,v⟩)
    subst j
    exact f x y b d z (fun b' d' => (p b' d').trans (k b' d').symm)
  · intro x b
    obtain ⟨c,p⟩ := code E T I B F G e m g x b
    obtain ⟨d,w,z,_⟩ := h c
    have q : exactSet E T I B F G x d := fun P => (w P).symm.trans (p P)
    obtain ⟨y,v,r,k⟩ := (q (G d i)).mp ⟨i,a,selfSame B _⟩
    exact ⟨y,⟨v,d,z,move E T I B F G e x y d q r,k⟩,e.2.1 _ _ r⟩

open ParityGuard Heights TestJoins
variable (U : ι → β → D Prop)
def grid :=
  (∀ j b, I j → B b → ∃ p, U j b p ∧ ¬later p False) ∧
  ∀ j b k d p q, I j → B b → I k → B d → U j b p → U k d q →
    (j = k ∧ b = d) ∨ later p (¬q)
def marked (M : ι → D β) (p : Prop) := ∃ j b, I j ∧ B b ∧ M j b ∧ U j b p
def readBit (u : Prop) (j : ι) (b : β) :=
  ∃ p, U j b p ∧ ¬later p False ∧ later p u
theorem universalEvents (d : grid I B U)
    (s : ∀ M, ∃ u, lub (marked I B U M) u) : universal I B (readBit U) := by
  intro M
  obtain ⟨u,h,k⟩ := s M
  refine ⟨u,?_⟩
  intro j l b v
  constructor
  · rintro ⟨p,r,n,m⟩
    em_cases f : M j b
    · exact f
    · apply False.elim
      apply n
      have z : later u (¬p) := by
        apply k
        rintro q ⟨i',b',g',h',e',f'⟩
        rcases d.2 i' b' j b q p g' h' l v f' r with ⟨t,x⟩|t
        · subst i'
          subst b'
          exact False.elim (f e')
        · exact t
      exact mpG (bTrans m z) (trueThere p)
  · intro f
    obtain ⟨p,r,w⟩ := d.1 j b l v
    exact ⟨p,r,w,h p ⟨j,b,l,v,f,r⟩⟩
theorem eventTransfer (e : equivR E) (m : size I E T)
    (f : faithful E T B F) (a : I i) (d : grid I B U)
    (s : ∀ M, ∃ u, lub (marked I B U M) u)
    (t : TCFor (rangeEq I B (readBit U))) : doable E T :=
  byRange E T I B F _ i e m (universalEvents I B U d s) f a t

#classicism_check equivalence readAt code move byRange universalEvents eventTransfer
#classicism_types equivalence readAt code move byRange universalEvents eventTransfer
end Classicism.RangeChoice
