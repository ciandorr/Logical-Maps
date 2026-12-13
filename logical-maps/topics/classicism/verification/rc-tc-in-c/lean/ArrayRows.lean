import Frequent
namespace Classicism.ArrayRows
open FinHist FinPower FutureRec PersistentChain Protected
open MaskTest Switches Heights GateWords
set_option linter.unusedSectionVars false
variable {ι σ τ : Type} [Ty ι] [Ty σ] [Ty τ]
abbrev Tab (ι σ : Type) := ι → σ → Prop
def linked (J X Y : D σ) :=
  ∃ F, small F ∧ ∀ j, J j → ¬F j → (X j ↔ Y j)
variable (I : D ι) (J : D σ)
def sameRows (X Y : Tab ι σ) := ∀ i, I i → linked J (X i) (Y i)
theorem rowEquiv : equivR (linked J) := by
  refine ⟨fun _ => ⟨nilH,smallZero,fun _ _ _ => Iff.rfl⟩,?_,?_⟩
  · rintro X Y ⟨F,t,b⟩
    exact ⟨F,t,fun j d v => (b j d v).symm⟩
  · rintro X Y Z ⟨F,t,b⟩ ⟨G,u,c⟩
    exact ⟨joinH F G,joinSmall t u,fun j d v =>
      (b j d (fun h => v (Or.inl h))).trans (c j d (fun h => v (Or.inr h)))⟩
theorem allRows : equivR (sameRows I J) :=
  ⟨fun X i _ => (rowEquiv J).1 (X i),
    fun _ _ h i d => (rowEquiv J).2.1 _ _ (h i d),
    fun _ _ _ h k i d => (rowEquiv J).2.2 _ _ _ (h i d) (k i d)⟩
variable (X Y : Tab ι σ)
def change (Z : Tab ι σ) (i : ι) (j : σ) := ¬(X i j ↔ Z i j)
def sparse (Z : Tab ι σ) := ∀ i, I i → ∃ F, small F ∧ ∀ j, J j → Z i j → F j
theorem alter (Z : Tab ι σ) (h : sparse I J Z) :
    sameRows I J X (change X Z) := by
  intro i d
  obtain ⟨F,t,b⟩ := h i d
  refine ⟨F,t,?_⟩
  intro j e v
  constructor
  · exact fun f g => v (b j e (g.mp f))
  · intro f
    em_cases k : X i j
    · exact k
    · exact False.elim (f ⟨fun a => False.elim (k a),
        fun a => False.elim (v (b j e a))⟩)
def dot (a : ι) (b : σ) (i : ι) (j : σ) := i = a ∧ j = b
def flip (a : ι) (b : σ) := change X (dot a b)
theorem one (a : ι) (b : σ) : sparse I J (dot a b) :=
  fun _ _ => ⟨addH nilH b,smallAdd _ _ smallZero,fun _ _ h => Or.inr h.2⟩
theorem bit (a : ι) (b : σ) : flip X a b a b ↔ ¬X a b :=
  ⟨fun h t => h ⟨fun _ => ⟨rfl,rfl⟩,fun _ => t⟩,
   fun h t => h (t.mpr ⟨rfl,rfl⟩)⟩
theorem elsewhere (a i : ι) (b j : σ) (h : ¬(i = a ∧ j = b)) :
    flip X a b i j ↔ X i j := by
  constructor
  · intro f
    em_cases k : X i j
    · exact k
    · exact False.elim (f ⟨fun a => False.elim (k a),fun a => False.elim (h a)⟩)
  · exact fun t d => h (d.mp t)
theorem diffTwice (u v : Prop) : ¬(¬(u ↔ v) ↔ v) ↔ u := by
  constructor
  · intro h
    em_cases t : u
    · exact t
    · apply False.elim
      apply h
      refine ⟨?_,fun c w => t (w.mpr c)⟩
      intro z
      em_cases c : v
      · exact c
      · exact False.elim (z ⟨fun x => False.elim (t x),fun x => False.elim (c x)⟩)
  · intro t h
    have k : ¬v := fun c => h.mpr c ⟨fun _ => c,fun _ => t⟩
    exact k (h.mp (fun z => k (z.mp t)))
theorem twice (a : ι) (b : σ) : flip (flip X a b) a b = X :=
  intensionality _ _ (nec% (show ∀ i, coex (flip (flip X a b) a b i) (X i)
    from fun i j => diffTwice (X i j) (dot a b i j)))

variable (p : Prop) (R : τ → D τ) (K : D τ → D τ)
def pick (x z : τ) := fragment R p x z ∧ K (fragment R p x) z
theorem full (s : Selector K) (x : τ) : ∃ z, pick p R K x z :=
  (s _ ⟨x,self R p x⟩).elim fun z k => ⟨z,k.1,k.2.1⟩
theorem picked (e : equivR R) (u : p) (x z : τ) (t : pick p R K x z) :
    R x z := implies R e p u x z t.1
theorem forceRow (e : □ (equivR R)) (x y : τ) (u : later p (R x y)) :
    fragment R p x y := by
  have k : equivR R → (p → R x y) → p → Q R x y :=
    fun f t d z => ⟨f.2.2 _ _ z (f.2.1 _ _ (t d)),f.2.2 _ _ z (t d)⟩
  exact modal_K _ _ (modal_K _ _ (nec% k) e) u
theorem together (s : Selector K) (x y z w : τ) (d : fragment R p x y)
    (k : pick p R K x z) (l : pick p R K y w) : z = w := by
  have t := exchange R p x y d
  have m := k.2
  rw [t] at m
  obtain ⟨_,_,_,b⟩ := s (fragment R p y) ⟨y,self R p y⟩
  exact (b z m).trans (b w l.2).symm
theorem kernel (e : □ (equivR R)) (s : Selector K) (x y z w : τ)
    (k : pick p R K x z) (l : pick p R K y w) :
    z = w ↔ later p (R x y) := by
  constructor
  · intro h
    subst w
    have f : equivR R → (p → Q R x z) ∧ (p → Q R y z) → p → R x y :=
      fun v t i => (t.1 i y).mpr ((t.2 i y).mp (v.1 y))
    exact modal_K _ _ (modal_K _ _ (nec% f) e)
      (modal_K _ _ (modal_K _ _ (nec% (show (p → Q R x z) → (p → Q R y z) →
        (p → Q R x z) ∧ (p → Q R y z) from And.intro)) k.1) l.1)
  · exact fun v => together p R K s x y z w (forceRow p R e x y v) k l
variable (S : D (Tab ι σ) → D (Tab ι σ))
def near (a : ι) (F : D σ) (X : Tab ι σ) :=
  ∃ Z, pick p (sameRows I J) S X Z ∧ ∀ j, J j → ¬F j → (X a j ↔ Z a j)
theorem cover (s : Selector S) (t : p) (a : ι) (u : I a) :
    ∃ F, small F ∧ near I J p S a F X := by
  obtain ⟨Z,k⟩ := full p (sameRows I J) S s X
  obtain ⟨F,f,d⟩ := picked p _ S (allRows I J) t X Z k a u
  exact ⟨F,f,Z,k,d⟩
theorem shared (s : Selector S) (Z U V : Tab ι σ) (v : later p (sparse I J Z))
    (k : pick p (sameRows I J) S X U)
    (l : pick p (sameRows I J) S (change X Z) V) : U = V :=
  (kernel p _ S (nec% (allRows I J)) s X _ U V k l).mpr
    (mpG (carry (nec% (alter I J X Z))) v)
theorem excludes (s : Selector S) (a : ι) (b : σ) (d : J b)
    (F : D σ) (n : ¬F b) (h : near I J p S a F X) :
    ¬near I J p S a F (flip X a b) := by
  obtain ⟨U,k,v⟩ := h
  rintro ⟨V,l,w⟩
  have e := shared I J X p S s _ U V (carry (nec% (one I J a b))) k l
  subst V
  have i := (v b d n).trans ((w b d n).symm.trans (bit X a b))
  exact i.mp (i.mpr (fun j => i.mp j j)) (i.mpr (fun j => i.mp j j))

#classicism_check rowEquiv allRows alter one bit elsewhere diffTwice twice full picked forceRow together kernel cover shared excludes
#classicism_types rowEquiv allRows alter one bit elsewhere diffTwice twice full picked forceRow together kernel cover shared excludes
end Classicism.ArrayRows
