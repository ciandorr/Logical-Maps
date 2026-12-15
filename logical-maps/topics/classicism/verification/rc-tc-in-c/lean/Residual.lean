import DownSets
namespace Classicism.Residual
open FinHist FutureRec Protected TruthBasis Switches SplitFailure DownSets
def shape (A : SetT) (W : RelT) :=
  wo A W ∧ ∀ p, A p → miss (prior A W p) p
def residual (X : SetT) :=
  (∃ p, X p) ∧ ∃ A W, shape A W ∧ X = miss A
def hit (F : Trial) := ∀ X, residual X → ∃ p, X p ∧ F X p
def unique (F : Trial) :=
  ∀ X Y, coex X Y → ∀ p q, F X p → F Y q → p = q
def stable (F : Trial) :=
  ∀ X Y, coex X Y → ∀ p, F X p → F Y p
def sel (T : Plane) (K : Trial) (X : SetT) (p : Prop) := X p ∧ DownSets.select T K X p
theorem chosen (T : Plane) (u : FailedCell.single coex T)
    (m : ∀ X, residual X → FailedCell.meets coex T X)
    (K : Trial) (k : Selector K) :
    hit (sel T K) ∧ unique (sel T K) ∧
      stable (sel T K) := by
  refine ⟨?_,?_,?_⟩
  · intro X i
    obtain ⟨Y,j,g⟩ := m X i
    obtain ⟨q,r⟩ := i.1
    obtain ⟨p,a,b,_⟩ := k Y ⟨q,(g q).mpr r⟩
    exact ⟨p,(g p).mp a,(g p).mp a,Y,j,g,b⟩
  · rintro X Z e p q ⟨c,Y,d,h,r⟩ ⟨_,U,b,j,a⟩
    have w := u Y U d b (fun s => ((h s).trans (e s)).trans (j s).symm)
    rw [← w] at a
    obtain ⟨_,_,_,s⟩ := k Y ⟨p,(h p).mpr c⟩
    exact (s p r).trans (s q a).symm
  · rintro X Z e p ⟨c,Y,d,h,r⟩
    exact ⟨(e p).mp c,Y,d,fun s => (h s).trans (e s),r⟩


variable (F : Trial)
theorem align (f : unique F) (A B : SetT) (W V : RelT)
    (u : tries F A W) (t : tries F B V) :
    initial A W B V ∨ initial B V A W := by
  rcases alternative A B W V u.1 with z|⟨a,i⟩
  · exact Or.inl z
  rcases alternative B A V W t.1 with z|⟨b,j⟩
  · exact Or.inr z
  have l := nestedGaps _ _ _ _ u.1 t.1 a b i j
  have r := nestedGaps _ _ _ _ t.1 u.1 b a j i
  have e := u.2 a i.1
  have d := t.2 b j.1
  have m := equalMiss _ _ (fun y => Iff.intro (l y) (r y))
  have n := equalMiss _ _ (fun y => Iff.intro (r y) (l y))
  have s := f _ _ (fun q => ⟨m q,n q⟩) a b e.2 d.2
  have k : ∀ y, prior A W a y ↔ prior B V b y := fun y => ⟨l y,r y⟩
  rw [← s] at k j
  exact False.elim (i.2.1 ⟨i.1,j.1,k⟩)

theorem past (f : unique F) (A : SetT) (W : RelT)
    (u : tries F A W) (a : Prop) (i : A a) :
    ∀ p, prior (field F) (order F) a p ↔ prior A W a p := by
  intro p
  constructor
  · rintro ⟨_,B,V,t,b,d,m⟩
    rcases align F f A B W V u t with q|q
    · exact ((q a i).2.2 p).mpr ⟨b,m⟩
    · exact ((q a d).2.2 p).mp ⟨b,m⟩
  · exact fun h => ⟨puts F A W u p h.1,A,W,u,h.1,i,h.2⟩
theorem linearR (f : unique F) (p q : Prop) (i : field F p) (j : field F q) :
    p = q ∨ order F p q ∨ order F q p := by
  obtain ⟨A,W,u,a⟩ := i
  obtain ⟨B,V,t,b⟩ := j
  have common : ∃ C U, tries F C U ∧ C p ∧ C q := by
    rcases align F f A B W V u t with h|h
    · exact ⟨B,V,t,(h p a).2.1,b⟩
    · exact ⟨A,W,u,a,(h q b).2.1⟩
  obtain ⟨C,U,w,k,l⟩ := common
  rcases w.1.2.2.1 _ _ k l with r|r|r
  · exact Or.inl r
  · exact Or.inr (Or.inl ⟨C,U,w,k,l,r⟩)
  · exact Or.inr (Or.inr ⟨C,U,w,l,k,r⟩)
theorem asymR (f : unique F) (p q : Prop) (_a : field F p) (b : field F q)
    (h : order F p q) (d : order F q p) : False := by
  obtain ⟨A,W,u,i,j,s⟩ := h
  exact u.1.1 p q i j s (((past F f A W u p i q).mp ⟨b,d⟩).2)
theorem transR (f : unique F) (p q r : Prop) (a : field F p) (_b : field F q)
    (_c : field F r) (h : order F p q) (d : order F q r) : order F p r := by
  obtain ⟨A,W,u,i,j,s⟩ := d
  have k := (past F f A W u q i p).mp ⟨a,h⟩
  exact ⟨A,W,u,k.1,j,u.1.2.1 _ _ _ k.1 i j k.2 s⟩
theorem minimumR (f : unique F) (D : SetT) (v : ∃ p, field F p ∧ D p) :
    ∃ p, first (field F) (order F) D p := by
  obtain ⟨p,⟨A,W,u,i⟩,d⟩ := v
  obtain ⟨q,j,k,t⟩ := u.1.2.2.2 D ⟨p,i,d⟩
  refine ⟨q,puts F A W u q j,k,?_⟩
  intro r a b
  rcases linearR F f r q a (puts F A W u q j) with e|e|e
  · exact Or.inl e
  · have h := (past F f A W u q j r).mp ⟨a,e⟩
    rcases t r h.1 b with z|z
    · exact Or.inl z
    · exact False.elim (u.1.1 _ _ j h.1 z h.2)
  · exact Or.inr e
theorem combine (f : unique F) (s : stable F) : tries F (field F) (order F) := by
  refine ⟨⟨asymR F f,transR F f,linearR F f,minimumR F f⟩,?_⟩
  intro a i
  obtain ⟨A,W,u,k⟩ := i
  have h := past F f A W u a k
  have l := equalMiss _ _ h
  have r := equalMiss _ _ (fun y => (h y).symm)
  obtain ⟨x,y⟩ := u.2 a k
  exact ⟨r a x,s _ _ (fun q => ⟨r q,l q⟩) a y⟩
theorem move (s : stable F) (A B : SetT) (x : Prop)
    (h : ∀ p, A p ↔ B p) (u : miss A x ∧ F (miss A) x) :
    miss B x ∧ F (miss B) x := by
  have l := equalMiss _ _ h
  have r := equalMiss _ _ (fun p => (h p).symm)
  exact ⟨l x u.1,s _ _ (fun q => ⟨l q,r q⟩) x u.2⟩
theorem longer (f : stable F) (A : SetT) (W : RelT) (h : tries F A W)
    (x : Prop) (u : miss A x ∧ F (miss A) x) :
    tries F (addH A x) (after A W x) := by
  have n : ¬A x := fun d => u.1.2 x d (nec% (show x → x from id))
  refine ⟨extendWO _ _ h.1 x n,?_⟩
  rintro p (t|t)
  · apply move F f _ _ p _ (h.2 p t)
    exact fun a => ⟨fun v => ⟨Or.inl v.1,v.1,Or.inr ⟨t,v.2⟩⟩,
      fun v => ⟨v.2.1,old _ _ _ _ _ n v.2 t⟩⟩
  · rw [t]
    exact move F f _ _ _ (fun a => ⟨fun i => ⟨Or.inl i,i,Or.inl rfl⟩,
      fun i => i.2.1⟩) u
theorem realize (f : unique F) (s : stable F) (t : hit F) : basis (field F) (order F) := by
  refine ⟨?_,minimumR F f,asymR F f⟩
  intro p h
  em_cases u : ∃ r, field F r ∧ r ∧ □ (r → p)
  · exact u
  · have v := combine F f s
    have i : miss (field F) p := ⟨h,fun r k s => u ⟨r,k,(v.2 r k).1.1,s⟩⟩
    obtain ⟨x,c,b⟩ := t (miss (field F)) ⟨⟨p,i⟩,_,_,⟨v.1,fun z d => (v.2 z d).1⟩,rfl⟩
    have m := longer F s _ _ v x ⟨c,b⟩
    exact False.elim (c.2 x (puts F _ _ m x (Or.inr rfl)) (nec% (show x → x from id)))

theorem necessary (rc : RC Prop) (n : ¬∃ B W, basis B W) : ¬covers residual := by
  obtain ⟨K,k⟩ := hasSelector rc
  rintro ⟨T,t,u⟩
  obtain ⟨h,y,s⟩ := chosen T t u K k
  exact n ⟨_,_,realize _ y s h⟩

#classicism_check chosen align past linearR asymR transR minimumR combine move longer realize necessary
#classicism_types chosen align past linearR asymR transR minimumR combine move longer realize necessary
end Classicism.Residual
