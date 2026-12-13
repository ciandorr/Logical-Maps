import Forest
namespace Classicism.BranchEnd
open FutureRec Forest Heights Compression
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (g : Prop) (r : ι → ι → Prop) (D : ι → Prop)
  (G : ι → σ → Prop)
def full (_x : σ) := True
def faithful := good D G ∧ ∀ a, mask D G a ≠ full
def target (y z : σ → Prop) :=
  ∃ b, D b ∧ mask D G b = y ∧ (z = full ∨ ∃ a, D a ∧ r b a ∧ mask D G a = z)
def field := (∀ x, D x → g ∧ later g (D x)) ∧ Chain r D
def init := ∀ a b, D a → r b a → D b
theorem toTop (a : ι) (d : D a) : target r D G (mask D G a) full :=
  ⟨a,d,rfl,Or.inl rfl⟩
theorem toEdge (a b : ι) (x : D a) (y : D b) (k : r a b) :
    target r D G (mask D G a) (mask D G b) := ⟨a,x,rfl,Or.inr ⟨b,y,k,rfl⟩⟩
theorem reflect (h : faithful D G) : Compression.back r (target r D G) (mask D G) := by
  rintro a y ⟨b,t,u,k⟩
  rcases k with z|⟨c,l,p,m⟩
  · exact False.elim (h.2 a z)
  · exact ⟨b,maskEq D G h.1 c a l m ▸ p,u⟩
theorem preTop : ∀ y, target r D G y full ↔
    ∃ b, D b ∧ mask D G b = y := by
  intro y
  constructor
  · rintro ⟨b,t,u,_⟩
    exact ⟨b,t,u⟩
  · rintro ⟨b,t,rfl⟩
    exact toTop r D G b t
theorem trans (h : faithful D G) (l : transitive r) : transitive (target r D G) := by
  rintro x y z u ⟨b,t,rfl,k⟩
  obtain ⟨c,d,rfl⟩ := reflect r D G h b x u
  obtain ⟨e,a,q,_⟩ := u
  have w := maskEq D G h.1 e c a q
  subst e
  rcases k with f|⟨m,p,v,j⟩
  · exact ⟨c,a,rfl,Or.inl f⟩
  · exact ⟨c,a,rfl,Or.inr ⟨m,p,l c b m d v,j⟩⟩
theorem linear (l : Chain r D) : Bisim.linearCuts (target r D G) := by
  rintro _ _ _ ⟨a,i,rfl,_⟩ ⟨b,j,rfl,_⟩
  em_cases e : a = b
  · exact Or.inl (congrArg (mask D G) e)
  · exact Or.inr ((l a b i j e).elim
      (fun k => Or.inl (toEdge r D G a b i j k))
      (fun k => Or.inr (toEdge r D G b a j i k)))
theorem persists (p : field g r D) (l : persistent g r) : persistent g (target r D G) := by
  rintro _ _ ⟨b,t,rfl,k⟩
  have j := p.1 b t
  refine ⟨j.1,?_⟩
  rcases k with e|⟨c,h,u,w⟩
  · subst_vars
    exact mpG (carry (nec% (toTop r D G b))) j.2
  · subst_vars
    exact mpG (mpG (mpG (carry (nec% (toEdge r D G b c))) j.2)
      (p.1 c h).2) (l b c u).2
theorem accessibleTarget (h : □ (faithful D G)) (a : ∀ x, accessible r x) :
    progress (target r D G) := by
  rintro _ _ ⟨b,_,rfl,_⟩
  exact transport r _ _ (modal_K _ _ (nec% (reflect r D G)) h) b (a b)
theorem lawsTarget (h : □ (faithful D G)) (a : ∀ x, accessible r x)
    (p : field g r D) (l : laws g r) : laws g (target r D G) :=
  ⟨trans r D G (box_elim h) l.1,linear r D G p.2,persists g r D G p l.2.2.1,
    accessibleTarget r D G h a⟩


variable (K : (σ → Prop) → σ → Prop) (E : σ → σ → Prop)
def active := later g (Selector K ∧ FutureRec.Equivalence E ∧ NoTransversal E)
def lab := values r K E (fun _ => False) D (fun _ _ => True)
theorem emptyOk : Partial E (fun _ => False) := fun _ _ h => False.elim h
theorem okRows (i : □ (inductionOn r)) (p : field g r D) (v : active g K E) :
    ∀ a, D a → Row (lab r D K E a) := by
  intro a u
  obtain ⟨k,e,n⟩ := now (p.1 a u).1 v
  let B := fun _ : σ => False
  let C := fun (_ : ι) (_ : σ) => True
  have z := separated r K E B D C i k e p.2
  have y := poolPartial E B D C _ e (emptyOk E) z
  have w := leftover E _ n y
  exact singleRow r K _ i k a
    (enough r E B D C _ e (fun _ _ x => ⟨x,True.intro,e.1 x⟩) w a u)
theorem okLab (a0 : ∃ x : σ, x = x) (i : □ (inductionOn r)) (p : field g r D) (v : active g K E) :
    faithful D (lab r D K E) := by
  have m := okRows g r D K E i p v
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a t
    obtain ⟨x,l,_⟩ := m a t
    exact ⟨x,l⟩
  · intro a b t u c
    obtain ⟨k,e,n⟩ := now (p.1 a t).1 v
    obtain ⟨x,l,_⟩ := m a t
    have z := separated r K E (fun _ => False) D (fun _ _ => True) i k e p.2
    exact (z.2 a b x x t u l ((c x).mp l) (e.1 x)).1
  · intro a h
    have all : ∀ x, mask D (lab r D K E) a x := by
      rw [h]
      exact fun _ => True.intro
    obtain ⟨x,_⟩ := a0
    have d := (all x).1
    obtain ⟨k,e,n⟩ := now (p.1 a d).1 v
    obtain ⟨y,l,j⟩ := m a d
    apply n
    refine ⟨fun _ => True,?_,fun z => ⟨z,True.intro,e.1 z⟩⟩
    exact fun b c _ _ _ => (j b (all b).2).trans (j c (all c).2).symm


variable (C : Tree (σ → Prop) → Prop)
abbrev Relation (σ : Type) := Tree (σ → Prop) → σ → Prop
variable (J : Relation σ)
def encoded (x : Tree (σ → Prop)) :=
  rank g (target (prior g) C J) (mask C J x)
def last := rank g (target (prior g) C J) full
theorem iso (u : branch g C) (t : faithful C J)
    (w : legal g (target (prior g) C J)) : ∀ a, C a → isoAt g (encoded g C J) a := by
  intro a d
  refine ⟨isRank g _ _,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨z,k,rfl⟩ := liftRank g _ _ _ h
    obtain ⟨b,l,rfl⟩ := reflect _ C J t a z k
    exact ⟨b,l,rfl⟩
  · rintro ⟨b,h,rfl⟩
    exact rankLt g _ _ _ w (toEdge (prior g) C J b a (u.2.1 a b d h) d h)
theorem endpoint (u : □ (branch g C)) (t : □ (faithful C J))
    (w : legal g (target (prior g) C J)) : ∀ y, prior g y (last g C J) ↔ C y := by
  have j := modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (iso g C J)) u) t) (modal_four _ w)
  apply imageExact g C (encoded g C J) (last g C J) u j
  intro y
  constructor
  · intro h
    obtain ⟨z,k,rfl⟩ := liftRank g _ _ _ h
    obtain ⟨b,l,rfl⟩ := (preTop (prior g) C J z).mp k
    exact ⟨b,l,rfl⟩
  · rintro ⟨b,d,rfl⟩
    exact rankLt g _ _ _ w (toTop (prior g) C J b d)
theorem toField (u : branch g C) : field g (prior g) C :=
  ⟨fun x t => ⟨(u.1 x t).1,(u.1 x t).2.2⟩,u.2.2⟩
theorem codeLegal (u : □ (branch g C)) (t : □ (faithful C J)) :
    legal g (target (prior g) C J) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (lawsTarget g (prior g) C J)) (modal_four _ t)) (nec% (wellFounded g)))
    (modal_K _ _ (nec% (toField g C)) u)) (nec% (forestLaws g))
def endOf := last g C (lab (prior g) C K E)
theorem selectCode (a0 : ∃ x : σ, x = x) (u : □ (branch g C)) (v : active g K E) :
    □ (faithful C (lab (prior g) C K E)) := by
  obtain ⟨x,_⟩ := a0
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (okLab g (prior g) C K E)) (nec% (show ∃ y : σ, y = y from ⟨x,rfl⟩)))
    (nec% (nec% (useInduction g)))) (modal_K _ _ (nec% (toField g C)) u)) (bare v)
theorem represents (a0 : ∃ x : σ, x = x) (u : □ (branch g C)) (v : active g K E) :
    □ (∀ y, prior g y (endOf g K E C) ↔ C y) := by
  have t := selectCode g K E C a0 u v
  have w := codeLegal g C _ u t
  exact modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (endpoint g C _))
    (modal_four _ u)) (modal_four _ t)) (modal_four _ w)
theorem cutId (a0 : ∃ x : σ, x = x) (u : □ (branch g C)) (v : active g K E) :
    (fun y => prior g y (endOf g K E C)) = C :=
  intensionality _ _ (represents g K E C a0 u v)
theorem notIn (a0 : ∃ x : σ, x = x) (u : □ (branch g C)) (v : active g K E) :
    ¬C (endOf g K E C) :=
  fun z => strict g _ ((box_elim (represents g K E C a0 u v) _).mpr z)
theorem roundTrip (a0 : ∃ x : σ, x = x) (v : active g K E)
    (x : Tree (σ → Prop)) (h : member g x) :
    endOf g K E (fun y => prior g y x) = x :=
  Forest.ext g _ _ (isRank g _ _) h
    (represents g K E _ a0 (nec% (cutBranch g x)) v)

#classicism_check toTop toEdge reflect preTop trans linear persists accessibleTarget lawsTarget emptyOk okRows okLab iso endpoint toField codeLegal selectCode represents cutId notIn roundTrip
#classicism_types toTop toEdge reflect preTop trans linear persists accessibleTarget lawsTarget emptyOk okRows okLab iso endpoint toField codeLegal selectCode represents cutId notIn roundTrip
end Classicism.BranchEnd
