import FieldSplit
namespace Classicism.GuardClique
open FinHist FinPower Protected PersistentChain FutureRec FailedCell FieldSplit
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
abbrev ListG (ι σ : Type) := ι → σ → Prop → Prop
variable (R : σ → Pred σ) (G : Patch σ) (v : Prop)
def cut (x : σ) (p : Prop) (y : σ) (q : Prop) := ◇ (v ∧ p ∧ q ∧ ¬ R x y)
def holds (a : σ) (r : Prop) (x : σ) (p : Prop) :=
  G x p ∧ p ∧ □ (r → R a x ∧ p)
def book (D : Pred σ) (I : Pred ι) (a : σ) (r : Prop) (U : ListG ι σ) :=
  (∀ i, I i → ∃ x p, U i x p) ∧
  (∀ i, I i → ∀ x p, U i x p → D x ∧ holds R G a r x p) ∧
  ∀ i j, I i → I j → i ≠ j → ∀ x p y q, U i x p → U j y q → cut R v x p y q
def possible (D : Pred σ) (I : Pred ι) (a : σ) :=
  ∃ r U, r ∧ book R G v D I a r U
def active (D : Pred σ) (I : Pred ι) (a : σ) := D a ∧ possible R G v D I a
def bundled (D : Pred σ) (I : Pred ι) (a : σ) (u : Prop) :=
  (¬ active R G v D I a ∧ u = True) ∨
    ∃ r U p, book R G v D I a r U ∧ G a p ∧ u = (r ∧ p)
theorem bundle (D : Pred σ) (I : Pred ι) (t : total G) :
    total (bundled R G v D I) := by
  intro a
  em_cases k : active R G v D I a
  · obtain ⟨_,r,U,j,b⟩ := k
    obtain ⟨p,h,m⟩ := t a
    exact ⟨_,Or.inr ⟨r,U,p,b,h,rfl⟩,j,m⟩
  · exact ⟨_,Or.inl ⟨k,rfl⟩,trivial⟩
theorem get (D : Pred σ) (I : Pred ι) (a : σ) (u : Prop) (i : active R G v D I a)
    (h : bundled R G v D I a u) :
    ∃ r U p, book R G v D I a r U ∧ G a p ∧ u = (r ∧ p) :=
  h.elim (fun t => False.elim (t.1 i)) id
theorem left (a b x : σ) (r p q : Prop) (w : holds R G a r x p)
    (z : ◇ ((v ∧ equivR R) ∧ r ∧ q ∧ ¬R a b)) : cut R v x p b q :=
  dia_mono _ _ (nec% (show ((v ∧ equivR R) ∧ r ∧ q ∧ ¬R a b) ∧
    (r → R a x ∧ p) → v ∧ p ∧ q ∧ ¬R x b from fun t =>
      ⟨t.1.1.1,(t.2 t.1.2.1).2,t.1.2.2.1,fun e => t.1.2.2.2
        (t.1.1.2.2.2 _ _ _ (t.2 t.1.2.1).1 e)⟩))
    (dia_and_of_dia_box _ _ z w.2.2)
theorem right (a b x : σ) (r p q : Prop) (w : holds R G a r x p)
    (z : ◇ ((v ∧ equivR R) ∧ r ∧ q ∧ ¬R a b)) : cut R v b q x p :=
  dia_mono _ _ (nec% (show ((v ∧ equivR R) ∧ r ∧ q ∧ ¬R a b) ∧
    (r → R a x ∧ p) → v ∧ q ∧ p ∧ ¬R b x from fun t =>
      ⟨t.1.1.1,t.1.2.2.1,(t.2 t.1.2.1).2,fun e => t.1.2.2.2
        (t.1.1.2.2.2 _ _ _ (t.2 t.1.2.1).1 (t.1.1.2.2.1 _ _ e))⟩))
    (dia_and_of_dia_box _ _ z w.2.2)
def next (U : ListG ι σ) (i : ι) (b : σ) (q : Prop) (j : ι) (x : σ) (p : Prop) :=
  (j = i ∧ x = b ∧ p = q) ∨ (j ≠ i ∧ U j x p)

theorem longer (D : Pred σ) (I : Pred ι) (i : ι) (a b : σ) (r q : Prop)
    (U : ListG ι σ) (h : book R G v D I a r U) (k : D b) (m : G b q)
    (t : q) (w : r) (d : R a b)
    (z : ◇ ((v ∧ equivR R) ∧ r ∧ q ∧ ¬R a b)) :
    possible R G v D (addH I i) a := by
  refine ⟨r ∧ R a b ∧ q,next U i b q,⟨w,d,t⟩,?_,?_,?_⟩
  · intro j e
    em_cases p : j = i
    · exact ⟨b,q,Or.inl ⟨p,rfl,rfl⟩⟩
    · obtain ⟨x,o,g⟩ := h.1 j (e.elim id (fun l => False.elim (p l)))
      exact ⟨x,o,Or.inr ⟨p,g⟩⟩
  · rintro j e x p (⟨_,l,s⟩|⟨n,l⟩)
    · rw [l,s]
      exact ⟨k,m,t,nec% (show r ∧ R a b ∧ q → R a b ∧ q from And.right)⟩
    · obtain ⟨g,c,u,f⟩ := h.2.1 j (e.elim id (fun t => False.elim (n t))) x p l
      exact ⟨g,c,u,modal_K _ _ (nec% (show (r → R a x ∧ p) → r ∧ R a b ∧ q →
        R a x ∧ p from fun o t => o t.1)) f⟩
  · intro j l e f m' x p y s α β
    rcases α with ⟨u,o,c⟩|⟨u,o⟩
    · rcases β with ⟨a',_,_⟩|⟨a',b'⟩
      · exact False.elim (m' (u.trans a'.symm))
      · rw [o,c]
        exact right R G v a b y r s q
          (h.2.1 l (f.elim id (fun t => False.elim (a' t))) y s b').2 z
    · have hj := e.elim id (fun t => False.elim (u t))
      rcases β with ⟨_,o',c⟩|⟨a',b'⟩
      · rw [o',c]
        exact left R G v a b x r p q (h.2.1 j hj x p o).2 z
      · exact h.2.2 j l hj (f.elim id (fun t => False.elim (a' t))) m' x p y s o b'

variable (B : Pred Prop) (W : Prop → Pred Prop)
def rich (I : Pred ι) :=
  equivR R → total G → v → RC σ → basis B W →
    ∀ D : Pred σ, ¬good R D → ∃ a, active R G v D I a
theorem emptyRich : rich R G v B W (nilH : Pred ι) := by
  intro _ _ _ _ _ D n
  em_cases z : ∃ a, D a
  · obtain ⟨a,b⟩ := z
    exact ⟨a,b,True,fun _ _ _ => False,trivial,fun _ h => False.elim h,
      fun _ h => False.elim h,fun _ _ h => False.elim h⟩
  · exact False.elim (n ⟨nilH,fun _ _ h => False.elim h,fun _ h => False.elim h,
        fun x d => False.elim (z ⟨x,d⟩)⟩)
theorem liftActive (D A : Pred σ) (I : Pred ι) (s : FinPower.inside D A) (a : σ)
    (h : active R G v A I a) : active R G v D I a := by
  obtain ⟨d,r,U,t,l,m,k⟩ := h
  exact ⟨s a d,r,U,t,l,fun i x y q g =>
    ⟨s y (m i x y q g).1,(m i x y q g).2⟩,k⟩
theorem still (I : Pred ι) (k : rich R G v B W I)
    (e : equivR R) (t : total G) (w : v) (rc : RC σ) (b : basis B W)
    (D : Pred σ) (h : ¬good R D) : ¬good R (active R G v D I) := by
  rintro ⟨T,i,j,m⟩
  have n := outside R e D T i (fun x o => (j x o).1) h
  obtain ⟨x,u⟩ := k e t w rc b _ n
  exact u.1.2 (m x (liftActive R G v D _ I (fun _ l => l.1) x u))

theorem advance (I : Pred ι) (i : ι) (k : rich R G v B W I) :
    rich R G v B W (addH I i) := by
  intro e t w rc b D h
  let A := active R G v D I
  obtain ⟨x,y,u,z,f,d,m,g,l,o,j,s⟩ := within R A (v ∧ equivR R) _
    e ⟨w,e⟩ (bundle R G v D I t) rc B W b (still R G v B W I k e t w rc b D h)
  obtain ⟨r,U,p,a,_,rfl⟩ := get R G v D I x u f g
  obtain ⟨r',_,q,_,c,rfl⟩ := get R G v D I y z d l
  have β := dia_mono _ _ (nec% (show (v ∧ equivR R) ∧ (r ∧ p) ∧ (r' ∧ q) ∧
      A x ∧ A y ∧ ¬R x y → (v ∧ equivR R) ∧ r ∧ q ∧ ¬R x y from
      fun u => ⟨u.1,u.2.1.1,u.2.2.1.2,u.2.2.2.2.2⟩)) s
  exact ⟨x,f.1,longer R G v D I i x y r q U a d.1 c j.2 o.1 m β⟩
theorem cliques (I : Pred ι) (s : small I) : rich R G v B W I :=
  recH s (rich R G v B W) ⟨nec% (emptyRich (ι := ι) R G v B W),
    nec% (advance (ι := ι) R G v B W)⟩
theorem failed (I : Pred ι) (s : small I)
    (e : equivR R) (t : total G) (w : v) (rc : RC σ) (b : basis B W)
    (D : Pred σ) (h : ¬good R D) : ¬good R (active R G v D I) :=
  still R G v B W I (cliques R G v B W I s) e t w rc b D h

#classicism_check bundle get left right longer emptyRich liftActive still advance cliques failed
#classicism_types bundle get left right longer emptyRich liftActive still advance cliques failed
end Classicism.GuardClique
