import FinPower
namespace Classicism.FinClique
open FinHist FinPower
set_option linter.unusedSectionVars false
variable {δ ι τ : Type} [Ty δ] [Ty ι] [Ty τ]

def over (I : Pred ι) (G : ι → Pred δ) := ∀ i, I i → ∃ x, G i x
def separates (I : Pred ι) (R : δ → Pred δ) (G : ι → Pred δ) :=
  ∀ i j, I i → I j → i ≠ j → ∀ x y, G i x → G j y → R x y
def inField (I : Pred ι) (A : Pred δ) (G : ι → Pred δ) :=
  ∀ i, I i → ∀ x, G i x → A x
def listOn (I : Pred ι) (R : δ → Pred δ) (A : Pred δ) :=
  ∃ G, over I G ∧ inField I A G ∧ separates I R G
def large (R : δ → Pred δ) (A : Pred δ) :=
  ∀ I : Pred δ, small I → listOn I R A

def clipped (G : ι → Pred δ) (I : Pred ι) :=
  over I G → ∃ T, small T ∧ ∀ i, I i → ∃ x, G i x ∧ T x
theorem clipStart (G : ι → Pred δ) : clipped G nilH :=
  fun _ => ⟨nilH,smallZero,fun _ k => False.elim k⟩
theorem clipStep (G : ι → Pred δ) (I : Pred ι) (i : ι)
    (h : clipped G I) : clipped G (addH I i) := by
  intro w
  obtain ⟨T,s,k⟩ := h (fun j a => w j (Or.inl a))
  obtain ⟨x,u⟩ := w i (Or.inr rfl)
  refine ⟨addH T x,smallAdd _ _ s,?_⟩
  rintro j (d|d)
  · obtain ⟨y,b,c⟩ := k j d
    exact ⟨y,b,Or.inl c⟩
  · rw [d]
    exact ⟨x,u,Or.inr rfl⟩
theorem clip (G : ι → Pred δ) {I : Pred ι} (h : small I) : clipped G I :=
  recH h (clipped G) ⟨nec% (clipStart G),nec% (clipStep G)⟩

variable (R : δ → Pred δ) (A : Pred δ)
def replenish := ∀ F : Pred δ, small F → ∃ x, A x ∧ ∀ y, F y → R x y ∧ R y x
def richList (I : Pred ι) :=
  replenish R A → ∃ G T, small T ∧ over I G ∧ inField I A G ∧
    inField I T G ∧ separates I R G
theorem emptyList : richList R A (nilH : Pred ι) :=
  fun _ => ⟨fun _ _ => False,nilH,smallZero,fun _ h => False.elim h,
    fun _ h => False.elim h,fun _ h => False.elim h,fun _ _ h => False.elim h⟩
def enlarge (G : ι → Pred δ) (i : ι) (x : δ) (j : ι) (y : δ) :=
  (j = i ∧ y = x) ∨ (j ≠ i ∧ G j y)
theorem inputs (G : ι → Pred δ) (i : ι) (x : δ) (j : ι) (y : δ)
    (I : Pred ι) (k : addH I i j) (e : enlarge G i x j y) :
    (j = i ∧ y = x) ∨ I j ∧ G j y :=
  e.elim Or.inl (fun z => Or.inr ⟨k.elim id (fun h => False.elim (z.1 h)),z.2⟩)

theorem newList (I : Pred ι) (i : ι) (h : richList R A I) :
    richList R A (addH I i) := by
  intro n
  obtain ⟨G,T,t,o,f,k,s⟩ := h n
  em_cases a : I i
  · have l : ∀ j, addH I i j → I j := fun _ d => d.elim id (fun e => e.symm ▸ a)
    exact ⟨G,T,t,fun j d => o j (l j d),fun j d => f j (l j d),
      fun j d => k j (l j d),fun j m d e => s j m (l j d) (l m e)⟩
  obtain ⟨x,v,b⟩ := n T t
  refine ⟨enlarge G i x,addH T x,smallAdd _ _ t,?_,?_,?_,?_⟩
  · rintro j (d|d)
    · obtain ⟨y,w⟩ := o j d
      exact ⟨y,Or.inr ⟨fun e => a (e ▸ d),w⟩⟩
    · exact ⟨x,Or.inl ⟨d,rfl⟩⟩
  · intro j d y u
    rcases inputs _ _ _ _ _ _ d u with ⟨_,e⟩|⟨m,w⟩
    · exact e.symm ▸ v
    · exact f j m y w
  · intro j d y u
    rcases inputs _ _ _ _ _ _ d u with ⟨_,e⟩|⟨m,w⟩
    · exact Or.inr e
    · exact Or.inl (k j m y w)
  · intro j l d e m y z u w
    rcases inputs _ _ _ _ _ _ d u with ⟨p,q⟩|⟨p,q⟩
    · rcases inputs _ _ _ _ _ _ e w with ⟨c,r⟩|⟨c,r⟩
      · exact False.elim (m (p.trans c.symm))
      · rw [q]
        exact (b z (k l c z r)).1
    · rcases inputs _ _ _ _ _ _ e w with ⟨c,r⟩|⟨c,r⟩
      · rw [r]
        exact (b y (k j p y q)).2
      · exact s j l p c m y z q r
theorem fill (I : Pred ι) (t : small I) : richList R A I :=
  recH t (richList R A) ⟨nec% (emptyList R A),nec% (newList R A)⟩
theorem many (n : replenish R A) : large R A := by
  intro I h
  obtain ⟨G,T,_,a,b,_,c⟩ := fill R A I h n
  exact ⟨G,a,b,c⟩
def infinite (δ : Type) := ∀ F : Pred δ, small F → ∃ x, ¬F x
theorem reindex (n : infinite δ) (k : large R A) (I : Pred ι) (t : small I) :
    listOn I R A := by
  have u : replenish (fun x y : δ => x ≠ y) (fun _ => True) := by
    intro F h
    obtain ⟨x,f⟩ := n F h
    exact ⟨x,trivial,fun y v => ⟨fun e => f (e.symm ▸ v),fun e => f (e ▸ v)⟩⟩
  obtain ⟨P,T,s,o,_,i,d⟩ := fill _ _ I t u
  obtain ⟨G,w,f,b⟩ := k T s
  refine ⟨fun j x => ∃ y, P j y ∧ G y x,?_,?_,?_⟩
  · intro j v
    obtain ⟨y,p⟩ := o j v
    obtain ⟨x,g⟩ := w y (i j v y p)
    exact ⟨x,y,p,g⟩
  · rintro j v x ⟨y,p,g⟩
    exact f y (i j v y p) x g
  · rintro j l v z jn x y ⟨c,p,g⟩ ⟨e,q,jg⟩
    exact b c e (i j v c p) (i l z e q) (d j l v z jn c e p q) x y g jg

theorem weaken (Q : δ → Pred δ) (B : Pred δ) (k : large R A)
    (h : inside B A) (s : ∀ x y, A x → A y → R x y → Q x y) : large Q B := by
  intro I t
  obtain ⟨G,o,i,d⟩ := k I t
  exact ⟨G,o,fun j v x u => h x (i j v x u),fun j l v w b x y u z =>
    s x y (i j v x u) (i l w y z) (d j l v w b x y u z)⟩

theorem badIndex (h : ¬large R A) : ∃ I : Pred δ, small I ∧ ¬listOn I R A := by
  em_cases k : ∃ I : Pred δ, small I ∧ ¬listOn I R A
  · exact k
  · apply False.elim
    apply h
    intro I t
    em_cases s : listOn I R A
    · exact s
    · exact False.elim (k ⟨I,t,s⟩)
theorem binary (B : Pred δ) (n : infinite δ) (k : large R (joinH A B)) :
    large R A ∨ large R B := by
  em_cases a : large R A
  · exact Or.inl a
  em_cases b : large R B
  · exact Or.inr b
  obtain ⟨I,t,f⟩ := badIndex R A a
  obtain ⟨J,u,w⟩ := badIndex R B b
  obtain ⟨G,o,s,h⟩ := reindex R _ n k _ (crossSmall t u)
  have dom : ∀ i j, I i → J j → cross I J (kv i j) :=
    fun i j v z => ⟨i,j,v,z,rfl⟩
  apply False.elim
  apply f
  refine ⟨fun i x => A x ∧ ∃ j, J j ∧ G (kv i j) x,?_,fun _ _ _ r => r.1,?_⟩
  · intro i hi
    em_cases d : ∃ x, A x ∧ ∃ j, J j ∧ G (kv i j) x
    · exact d
    · apply False.elim
      apply w
      refine ⟨fun j => G (kv i j),fun j hj => o _ (dom i j hi hj),?_,?_⟩
      · intro j hj x g
        exact (s _ (dom i j hi hj) x g).elim
          (fun z => False.elim (d ⟨x,z,j,hj,g⟩)) id
      · intro j l hj hl e
        exact h _ _ (dom i j hi hj) (dom i l hi hl)
          (fun z => e (coords _ _ _ _ z).2)
  · rintro i l hi hl e x y ⟨_,j,hj,g⟩ ⟨_,m,hm,v⟩
    exact h _ _ (dom i j hi hj) (dom l m hl hm) (fun z => e (coords _ _ _ _ z).1) x y g v

def unionF (P : τ → Pred δ) (C : Pred τ) (x : δ) := ∃ c, C c ∧ P c x
def testMany (P : τ → Pred δ) (C : Pred τ) :=
  infinite δ → large R (unionF P C) → ∃ c, C c ∧ large R (P c)
theorem testZero (P : τ → Pred δ) : testMany R P nilH := by
  intro n k
  obtain ⟨x,_⟩ := n _ smallZero
  obtain ⟨G,o,h,_⟩ := k _ (smallAdd nilH x smallZero)
  obtain ⟨y,t⟩ := o x (Or.inr rfl)
  obtain ⟨c,d,_⟩ := h x (Or.inr rfl) y t
  exact False.elim d
theorem testAdd (P : τ → Pred δ) (C : Pred τ) (c : τ) (h : testMany R P C) :
    testMany R P (addH C c) := by
  intro n k
  have u : inside (joinH (unionF P C) (P c)) (unionF P (addH C c)) := by
    rintro x ⟨j,(w|w),b⟩
    · exact Or.inl ⟨j,w,b⟩
    · rw [w] at b
      exact Or.inr b
  rcases binary R _ _ n (weaken R _ R _ k u (fun _ _ _ _ d => d)) with z|z
  · obtain ⟨j,i,w⟩ := h n z
    exact ⟨j,Or.inl i,w⟩
  · exact ⟨c,Or.inr rfl,z⟩
theorem oneColor (P : τ → Pred δ) {C : Pred τ} (h : small C) :
    testMany R P C :=
  recH h (testMany R P) ⟨nec% (testZero R P),nec% (testAdd R P)⟩

#classicism_check clipStart clipStep clip emptyList inputs newList fill many reindex weaken badIndex binary testZero testAdd oneColor
#classicism_types clipStart clipStep clip emptyList inputs newList fill many reindex weaken badIndex binary testZero testAdd oneColor
end Classicism.FinClique
