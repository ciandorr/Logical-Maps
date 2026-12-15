import Classicism.Tools.Check
import Classicism.Tools.TypeSystem
import Classicism.Background.Necessity

/- Modal well-founded recursion in C. The relation r need not be persistent or transitive.
   Only the induction and locality assumptions are used. -/
namespace Classicism.FutureRec
set_option linter.unusedSectionVars false
variable {ι σ : Type} [Ty ι] [Ty σ]
variable (r : ι → ι → Prop) (F : (ι → σ → Prop) → ι → σ → Prop)

def below (P : ι → Prop) (a : ι) := □ (∀ b, r b a → P b)
def inductionOn := ∀ P : ι → Prop, □ (∀ a, below r P a → P a) → ∀ a, P a
def localAt := ∀ (H I : ι → σ → Prop) (a : ι),
  below r (fun b => H b = I b) a → F H a = F I a

def correct (H : ι → σ → Prop) (X : ι → Prop) :=
  □ (∀ a, □ (X a) → H a = F H a ∧ below r (fun b => □ (X b)) a)
def covers (a : ι) (H : ι → σ → Prop) := ∃ X, correct r F H X ∧ □ (X a)
def solved (a : ι) := ∃ H, covers r F a H
def uniqueAt (a : ι) := ∀ H I, covers r F a H → covers r F a I → H a = I a
def merge (a : ι) (x : σ) := ∃ H, covers r F a H ∧ H a x

theorem liftBelow (P Q : ι → Prop) (a : ι) (h : □ (∀ b, P b → Q b)) :
    below r P a → below r Q a :=
  modal_K _ _ (modal_K _ _ (nec% (show (∀ b, P b → Q b) →
    (∀ b, r b a → P b) → ∀ b, r b a → Q b from
    fun k g b t => k b (g b t))) h)

theorem covEq (a : ι) (H : ι → σ → Prop) (h : covers r F a H) : H a = F H a :=
  h.elim fun _ w => (box_elim w.1 a w.2).1

theorem toCov (a : ι) (H : ι → σ → Prop) (X : ι → Prop) :
    correct r F H X → □ (X a) → covers r F a H :=
  fun w v => ⟨X,w,v⟩

theorem covPers (a : ι) (H : ι → σ → Prop) (h : covers r F a H) : □ (covers r F a H) :=
  h.elim fun X w => modal_K _ _ (modal_K _ _ (nec% (toCov r F a H X))
    (modal_four _ w.1)) (modal_four _ w.2)

theorem covBelow (a : ι) (H : ι → σ → Prop) (h : covers r F a H) :
    below r (fun b => covers r F b H) a := by
  obtain ⟨X,k,w⟩ := h
  have t := (box_elim k a w).2
  exact liftBelow r (fun b => □ (X b)) (fun b => covers r F b H) a
    (modal_K _ _ (nec% (show correct r F H X → ∀ b, □ (X b) → covers r F b H from
      fun c b hb => toCov r F b H X c hb)) (modal_four _ k)) t

theorem uniqStep (h : localAt r F) : ∀ a, below r (uniqueAt r F) a → uniqueAt r F a := by
  intro a k H I c d
  have bc := covBelow r F a H c
  have bd := covBelow r F a I d
  have u : below r (fun b => H b = I b) a :=
    modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (show
      (∀ b, r b a → uniqueAt r F b) →
      (∀ b, r b a → covers r F b H) →
      (∀ b, r b a → covers r F b I) →
      ∀ b, r b a → H b = I b from
      fun p q s b t => p b t H I (q b t) (s b t))) k) bc) bd
  exact (covEq r F a H c).trans ((h H I a u).trans (covEq r F a I d).symm)

theorem uniqueAll (hi : inductionOn r) (hl : □ (localAt r F)) : ∀ a, uniqueAt r F a :=
  hi (uniqueAt r F) (modal_K _ _ (nec% (uniqStep r F)) hl)

def agree := ∀ (a : ι) H, covers r F a H → merge r F a = H a
def sound := ∀ a, solved r F a → merge r F a = F (merge r F) a

theorem area (a : ι) (H : ι → σ → Prop) (h : uniqueAt r F a) (k : covers r F a H) :
    ∀ x, merge r F a x ↔ H a x := by
  intro x
  constructor
  · rintro ⟨I,u,v⟩
    rw [← h I H u k]
    exact v
  · exact fun v => ⟨H,k,v⟩

theorem agreement (u : □ (∀ a, uniqueAt r F a)) : agree r F := by
  intro a H c
  have k := converse_barcan (uniqueAt r F) u a
  exact intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% (area r F a H)) k)
    (covPers r F a H c))

theorem soundness (h : localAt r F) (u : □ (agree r F)) : sound r F := by
  rintro a ⟨H,c⟩
  have b := liftBelow r (fun i => covers r F i H) (fun i => merge r F i = H i) a
    (modal_K _ _ (nec% (show agree r F → ∀ i, covers r F i H → merge r F i = H i from
      fun t i => t i H)) u) (covBelow r F a H c)
  exact (box_elim u a H c).trans ((covEq r F a H c).trans (h _ _ _ b).symm)

theorem solvedPers (a : ι) (h : solved r F a) : □ (solved r F a) :=
  h.elim fun H c =>
    modal_K _ _ (nec% (show covers r F a H → solved r F a from
      fun t => ⟨H,t⟩)) (covPers r F a H c)

theorem solvedBelow (a : ι) (h : solved r F a) : below r (solved r F) a :=
  h.elim fun H c => liftBelow r (fun i => covers r F i H) (solved r F) a
    (nec% (show ∀ i, covers r F i H → solved r F i from fun _ t => ⟨H,t⟩))
    (covBelow r F a H c)

def added (a b : ι) := solved r F b ∨ b = a
theorem addedBelow (a b : ι) (w : below r (solved r F) a)
    (hb : □ (added r F a b)) : below r (solved r F) b :=
  (box_elim hb).elim (solvedBelow r F b) fun k => k.symm ▸ w

theorem addEq (a : ι) (h : localAt r F) (u : □ (sound r F))
    (w : below r (solved r F) a) :
    ∀ b, □ (added r F a b) →
      F (merge r F) b = F (F (merge r F)) b ∧ below r (fun i => □ (added r F a i)) b := by
  intro b hb
  have t := addedBelow r F a b w hb
  constructor
  · exact h _ _ b (liftBelow r (solved r F)
      (fun z => merge r F z = F (merge r F) z) b u t)
  · apply liftBelow r (solved r F) _ b _ t
    exact nec% (show ∀ i, solved r F i → □ (added r F a i) from
      fun i k => modal_K _ _ (nec% (show solved r F i → added r F a i from
        fun v => Or.inl v)) (solvedPers r F i k))

theorem addSolution (hl : □ (localAt r F)) (u : □ (sound r F)) :
    ∀ a, below r (solved r F) a → solved r F a := by
  intro a w
  have k : correct r F (F (merge r F)) (added r F a) :=
    modal_K _ _ (modal_K _ _ (modal_K _ _ (nec% (addEq r F a)) hl)
      (modal_four _ u)) (modal_four _ w)
  exact ⟨F (merge r F), added r F a,k,nec% (show added r F a a from Or.inr rfl)⟩

theorem recursive (hi : □ (inductionOn r)) (hl : □ (localAt r F)) :
    ∀ a, merge r F a = F (merge r F) a := by
  have c := modal_K _ _ (modal_K _ _ (nec% (uniqueAll r F)) hi) (modal_four _ hl)
  have d := modal_K _ _ (nec% (agreement r F)) (modal_four _ c)
  have u := modal_K _ _ (modal_K _ _ (nec% (soundness r F)) hl) (modal_four _ d)
  have s := box_elim hi (solved r F)
    (modal_K _ _ (modal_K _ _ (nec% (addSolution r F)) (modal_four _ hl))
      (modal_four _ u))
  exact fun a => box_elim u a (s a)

/- Choice for recursive specifications. Only the selector on properties of σ is used.
   The graph acts on the exact restricted history, not a coextensive copy. -/
def cut (H : ι → σ → Prop) (a b : ι) (x : σ) := r b a ∧ H b x

theorem cutExt (H I : ι → σ → Prop) (a : ι) (k : ∀ b, r b a → H b = I b) :
    ∀ b x, cut r H a b x ↔ cut r I a b x := by
  intro b x
  constructor
  · rintro ⟨l,h⟩
    exact ⟨l,(k b l) ▸ h⟩
  · rintro ⟨l,h⟩
    exact ⟨l,(k b l).symm ▸ h⟩

theorem cutEq (H I : ι → σ → Prop) (a : ι) (k : below r (fun b => H b = I b) a) :
    cut r H a = cut r I a :=
  intensionality _ _ (modal_K _ _ (nec% (cutExt r H I a)) k)

variable (S : (σ → Prop) → σ → Prop) (U : ι → (ι → σ → Prop) → σ → Prop)
def Selector := ∀ B : σ → Prop, (∃ x, B x) → ∃ x, B x ∧ S B x ∧ ∀ y, S B y → y = x
def RC (α : Type) := ∀ V : (α → Prop) → α → Prop, (∀ b, ∃ x, V b x) →
  ∃ K : (α → Prop) → α → Prop, ∀ b, ∃ x, K b x ∧ (∀ y, K b y → y = x) ∧ V b x

theorem hasSelector (rc : RC σ) : ∃ K : (σ → Prop) → σ → Prop, Selector K := by
  let V := fun (b : σ → Prop) x => b x ∨ ¬ ∃ y, b y
  em_cases ex : ∃ x : σ, x = x
  · have ser : ∀ b, ∃ x, V b x := by
      intro b
      em_cases t : ∃ y, b y
      · exact t.elim fun y hy => ⟨y,Or.inl hy⟩
      · exact ex.elim fun y _ => ⟨y,Or.inr t⟩
    obtain ⟨K,h⟩ := rc V ser
    refine ⟨K,?_⟩
    intro B hB
    obtain ⟨x,k,e,w⟩ := h B
    exact ⟨x,w.elim id (fun n => False.elim (n hB)),k,e⟩
  · exact ⟨fun _ _ => False, fun _ h => h.elim fun x _ => False.elim (ex ⟨x,rfl⟩)⟩

def chooseStep (H : ι → σ → Prop) (a : ι) (x : σ) :=
  U a (cut r H a) x ∧ S (U a (cut r H a)) x

theorem chooseLocal : localAt r (chooseStep r S U) := by
  intro H I a k
  exact congrArg (fun Z => fun x => U a Z x ∧ S (U a Z) x) (cutEq r H I a k)

def graph := merge r (chooseStep r S U)
theorem graphEq (hi : □ (inductionOn r)) (a : ι) :
    graph r S U a = chooseStep r S U (graph r S U) a :=
  recursive r _ hi (nec% (chooseLocal r S U)) a

def Row (B : σ → Prop) := ∃ x, B x ∧ ∀ y, B y → y = x
theorem graphRule (hi : □ (inductionOn r)) (a : ι) (x : σ)
    (v : graph r S U a x) : U a (cut r (graph r S U) a) x := by
  rw [graphEq r S U hi a] at v
  exact v.1
theorem singleRow (hi : □ (inductionOn r)) (hs : Selector S) (a : ι)
    (v : ∃ x, U a (cut r (graph r S U) a) x) : Row (graph r S U a) := by
  obtain ⟨x,b,k,p⟩ := hs _ v
  rw [graphEq r S U hi a]
  exact ⟨x,⟨b,k⟩,fun y h => p y h.2⟩

theorem dependentChoice (hi : □ (inductionOn r)) (rc : RC σ)
    (h : ∀ a H, ∃ x, U a H x) :
    ∃ G : ι → σ → Prop, ∀ a, Row (G a) ∧ ∀ x, G a x → U a (cut r G a) x := by
  obtain ⟨K,hk⟩ := hasSelector rc
  exact ⟨graph r K U,fun a => ⟨singleRow r K U hi hk a (h a _),graphRule r K U hi a⟩⟩

/- Application when transversal choice fails. D only has to be comparable at the
   evaluation point. B is any admitted partial transversal. Each C a covers all classes. -/
variable (E : σ → σ → Prop) (B : σ → Prop) (D : ι → Prop) (C : ι → σ → Prop)
def Equivalence := (∀ x, E x x) ∧ (∀ x y, E x y → E y x) ∧
  ∀ x y z, E x y → E y z → E x z
def Partial := ∀ x y, B x → B y → E x y → x = y
def Cover := ∀ x, ∃ y, B y ∧ E x y
def NoTransversal := ¬ ∃ T : σ → Prop, Partial E T ∧ Cover E T
def Chain := ∀ a b, D a → D b → a ≠ b → r a b ∨ r b a
def avoid (a : ι) (H : ι → σ → Prop) (x : σ) :=
  C a x ∧ (∀ y, B y → ¬E x y) ∧ ∀ b y, D b → H b y → ¬E x y
def values := graph r S (avoid E B D C)

variable (G : ι → σ → Prop)
def pool (x : σ) := B x ∨ ∃ a, D a ∧ G a x
def Separates :=
  (∀ a x, D a → G a x → C a x ∧ ∀ y, B y → ¬E x y) ∧
  (∀ a b x y, D a → D b → G a x → G b y → E x y → a = b ∧ x = y)

theorem separated (hi : □ (inductionOn r)) (hs : Selector S)
    (e : Equivalence E) (d : Chain r D) : Separates E B D C (values r S E B D C) := by
  let U := avoid E B D C
  have v := graphRule r S U hi
  constructor
  · intro a x _ h
    exact ⟨(v a x h).1,(v a x h).2.1⟩
  · intro a b x y da db hx hy k
    em_cases t : a = b
    · subst b
      obtain ⟨z,_,p⟩ := singleRow r S U hi hs a ⟨x,v a x hx⟩
      exact ⟨rfl,(p _ hx).trans (p _ hy).symm⟩
    · rcases d a b da db t with l|l
      · exact False.elim ((v b y hy).2.2 a x da ⟨l,hx⟩ (e.2.1 _ _ k))
      · exact False.elim ((v a x hx).2.2 b y db ⟨l,hy⟩ k)

theorem poolPartial (e : Equivalence E) (p : Partial E B) (s : Separates E B D C G) :
    Partial E (pool B D G) := by
  rintro x y (bx|⟨a,da,ax⟩) (by'|⟨b,db,by'⟩) h
  · exact p _ _ bx by' h
  · exact False.elim ((s.1 b _ db by').2 _ bx (e.2.1 _ _ h))
  · exact False.elim ((s.1 a _ da ax).2 _ by' h)
  · exact (s.2 a b x y da db ax by' h).2

theorem leftover (n : NoTransversal E) (p : Partial E B) :
    ∃ x, ∀ y, B y → ¬E x y := by
  em_cases k : ∃ x, ∀ y, B y → ¬E x y
  · exact k
  · apply False.elim
    apply n
    refine ⟨B,p,?_⟩
    intro x
    em_cases h : ∃ y, B y ∧ E x y
    · exact h
    · exact False.elim (k ⟨x,fun y t w => h ⟨y,t,w⟩⟩)

theorem enough (e : Equivalence E) (c : ∀ a, D a → Cover E (C a))
    (w : ∃ x, ∀ y, pool B D G y → ¬E x y) (a : ι) (ha : D a) :
    ∃ z, avoid E B D C a (cut r G a) z := by
  obtain ⟨x,hx⟩ := w
  obtain ⟨z,hz,k⟩ := c a ha x
  exact ⟨z,hz, fun y hy l => hx y (Or.inl hy) (e.2.2 _ _ _ k l),
    fun b y db t l => hx y (Or.inr ⟨b,db,t.2⟩) (e.2.2 _ _ _ k l)⟩

theorem manyClasses (hi : □ (inductionOn r)) (rc : RC σ)
    (e : Equivalence E) (n : NoTransversal E) (p : Partial E B)
    (d : Chain r D) (c : ∀ a, D a → Cover E (C a)) :
    ∃ H : ι → σ → Prop, (∀ a, D a → Row (H a)) ∧ Separates E B D C H ∧
      Partial E (pool B D H) ∧ ∃ x, ∀ y, pool B D H y → ¬E x y := by
  obtain ⟨K,hk⟩ := hasSelector rc
  have s := separated r K E B D C hi hk e d
  have pc := poolPartial E B D C _ e p s
  have w := leftover E _ n pc
  exact ⟨values r K E B D C, fun a ha => singleRow r K _ hi hk a
    (enough r E B D C _ e c w a ha),s,pc,w⟩

/- Modal accessibility, calculated at the current point.
   Restricting the source of each edge to accessible labels gives unconditional
   boxed modal induction. This leaves all edges inside the chosen set D intact. -/
def progressive (P : ι → Prop) := □ (∀ a, below r P a → P a)
def accessible (a : ι) := □ (∀ P, progressive r P → P a)
def trim (b a : ι) := r b a ∧ accessible r b

theorem accAt (P : ι → Prop) (h : progressive r P) :
    ∀ b, accessible r b → P b := fun _ u => box_elim u P h

theorem accStep : ∀ a, below r (accessible r) a → ∀ P, progressive r P → P a := by
  intro a k P h
  exact box_elim h a (liftBelow r _ _ a
    (modal_K _ _ (nec% (accAt r P)) (modal_four _ h)) k)

theorem accProgress : ∀ a, below r (accessible r) a → accessible r a := by
  intro a k
  exact modal_K _ _ (nec% (accStep r a)) (modal_four _ k)

theorem allAcc (h : inductionOn r) : ∀ a, accessible r a :=
  h (accessible r) (nec% (accProgress r))

theorem trimProgress (P : ι → Prop) (k : ∀ a, below (trim r) P a → P a) :
    ∀ a, below r P a → P a := by
  intro a t
  apply k
  exact modal_K _ _ (nec% (show (∀ b, r b a → P b) → ∀ b, trim r b a → P b from
    fun w _ z => w _ z.1)) t

theorem trimInduction : inductionOn (trim r) := by
  intro P h a
  have k := modal_K _ _ (nec% (trimProgress r P)) h
  apply box_elim h
  exact modal_K _ _ (nec% (show progressive r P → ∀ b, trim r b a → P b from
    fun p b v => accAt r P p b v.2)) (modal_four _ k)

theorem classesForAccessible (d : Chain r D) (acc : ∀ a, D a → accessible r a)
    (rc : RC σ) (e : Equivalence E) (n : NoTransversal E) (p : Partial E B)
    (c : ∀ a, D a → Cover E (C a)) :
    ∃ H : ι → σ → Prop, (∀ a, D a → Row (H a)) ∧ Separates E B D C H ∧
      Partial E (pool B D H) ∧ ∃ x, ∀ y, pool B D H y → ¬E x y := by
  have t : Chain (trim r) D := fun a b ha hb h =>
    (d a b ha hb h).elim (fun v => Or.inl ⟨v,acc a ha⟩) (fun v => Or.inr ⟨v,acc b hb⟩)
  exact manyClasses (trim r) E B D C (nec% (trimInduction r)) rc e n p t c

def internalWF := ∀ P : ι → Prop,
  (∀ a, D a → (∀ b, r b a → P b) → P a) → ∀ a, D a → P a
def localWI := ∀ a, D a → ∀ P : ι → Prop, (∀ b, r b a → □ (P b)) → below r P a

theorem segmentCriterion (h : internalWF r D) (k : localWI r D) :
    ∀ a, D a → accessible r a :=
  h (accessible r) fun a ha p => accProgress r a
    (k a ha (accessible r) (fun b t => modal_four _ (p b t)))

theorem classesBySegments (d : Chain r D) (h : internalWF r D) (k : localWI r D)
    (rc : RC σ) (e : Equivalence E) (n : NoTransversal E) (p : Partial E B)
    (c : ∀ a, D a → Cover E (C a)) :
    ∃ H : ι → σ → Prop, (∀ a, D a → Row (H a)) ∧ Separates E B D C H ∧
      Partial E (pool B D H) ∧ ∃ x, ∀ y, pool B D H y → ¬E x y :=
  classesForAccessible r E B D C d (segmentCriterion r D h k) rc e n p c

#classicism_check liftBelow covEq toCov covPers covBelow uniqStep uniqueAll area agreement soundness solvedPers solvedBelow addedBelow addEq addSolution recursive cutExt cutEq hasSelector chooseLocal graphEq graphRule singleRow dependentChoice separated poolPartial leftover enough manyClasses accAt accStep accProgress allAcc trimProgress trimInduction classesForAccessible segmentCriterion classesBySegments
#classicism_types liftBelow covEq toCov covPers covBelow uniqStep uniqueAll area agreement soundness solvedPers solvedBelow addedBelow addEq addSolution recursive cutExt cutEq hasSelector chooseLocal graphEq graphRule singleRow dependentChoice separated poolPartial leftover enough manyClasses accAt accStep accProgress allAcc trimProgress trimInduction classesForAccessible segmentCriterion classesBySegments
end Classicism.FutureRec
