import UniversalHeight

namespace Classicism.GuardCompare
open PersistentChain FutureRec Heights UniversalHeight
set_option linter.unusedSectionVars false
variable {σ α τ : Type} [Ty σ] [Ty α] [Ty τ]
variable {g p q : Prop}
theorem narrow {v : Prop} (s : later p g) (u : later g v) : later p v :=
  mpG (carry u) s
theorem relSteady (s : later p g) (D : α → Prop) (k : steady g D) : steady p D :=
  fun a t => narrow s (k a t)
theorem relWI (s : later p g) (D : α → Prop) (k : wi g D) : wi p D := by
  intro P h
  have y := narrow s (k (fun a => p → P a) (fun a z => carry (h a z)))
  exact mpG (mpG (carry (nec% (show (∀ a, D a → p → P a) → p → ∀ a, D a → P a
    from fun l w a d => l a d w))) y) (trueThere p)

theorem weakerLegal (s : later p g) (u : p) (D : α → Prop) (r : α → α → Prop)
    (k : legal g D r) : legal p D r := by
  refine ⟨k.1,?_⟩
  intro a h
  have z : later p (∀ b, UniversalHeight.cut g D r a b ↔ UniversalHeight.cut p D r a b) :=
    mpG (mpG (carry (nec% (show g → p → ∀ b, UniversalHeight.cut g D r a b ↔
      UniversalHeight.cut p D r a b from fun v w b =>
        ⟨fun e => ⟨w,e.2⟩,fun e => ⟨v,e.2⟩⟩))) s) (trueThere p)
  obtain ⟨f,w,t⟩ := k.2 a h
  refine ⟨?_, wiReplace p _ _ u z (relWI s _ w),?_⟩
  · intro b e
    have l := narrow s (f b ((now u z b).mpr e))
    exact mpG (mpG (carry (nec% (show p → UniversalHeight.cut g D r a b →
      UniversalHeight.cut p D r a b from fun j v => ⟨j,v.2⟩))) (trueThere p)) l
  · exact fun x m y d j => (now u z y).mp (t x ((now u z x).mpr m) y d j)

theorem relLegal (s : later p g) (D : α → Prop) (r : α → α → Prop)
    (l : later g (legal g D r)) : later p (legal p D r) :=
  mpG (mpG (mpG (carry (nec% (show later p g → p → legal g D r → legal p D r
    from fun t j => weakerLegal t j D r))) (again s)) (trueThere p)) (narrow s l)

variable (D : α → Prop) (r : α → α → Prop) (R : σ → σ → Prop)
    (K : (σ → Prop) → σ → Prop)
def mapping (p : Prop) := merge (dep p D r) (mapStep p D r R K)
theorem matchPoint (u : p) (s : active p R K) (l : later p (legal p D r))
    (d : steady p D) : ∀ a, D a → matchAt p D r R K (mapping D r R K p) a :=
  fun a z => now u (matchAll p D r R K _ u s l d
    (recursive _ _ (useEverywhere p D r l) (nec% (stepLocal p D r R K))) a z)
theorem matchThere (s : active p R K) (l : later p (legal p D r))
    (d : later p (steady p D)) :
    later p (∀ a, D a → matchAt p D r R K (mapping D r R K p) a) :=
  mpG (mpG (mpG (mpG (carry (nec% (show p → active p R K → later p (legal p D r) →
    steady p D → ∀ a, D a → matchAt p D r R K (mapping D r R K p) a from
    fun u => matchPoint D r R K u))) (trueThere p)) (again s)) (again l)) d

/- The inverse image of a rigid cut under a map which continues to be
   injective is rigid if the cut is currently covered. -/
variable (F : α → τ) (B : τ → Prop)
def mono := ∀ a b, D a → D b → F a = F b → a = b
def coversD := ∀ y, B y → ∃ a, D a ∧ F a = y
def inverse (a : α) := D a ∧ B (F a)

theorem keepCover (k : steady p D) (w : wi p B) (t : coversD D F B) :
    later p (coversD D F B) := by
  apply w (fun y => ∃ a, D a ∧ F a = y)
  intro y h
  obtain ⟨a,z,rfl⟩ := t _ h
  exact mpG (carry (nec% (show D a → ∃ b, D b ∧ F b = F a from
    fun d => ⟨a,d,rfl⟩))) (k a z)

theorem pullWI (m : later p (mono D F)) (w : wi p B) (t : coversD D F B)
    (k : steady p D) : wi p (inverse D F B) := by
  intro P h
  let Q := fun y => ∀ a, D a → F a = y → P a
  have l : ∀ y, B y → later p (Q y) := by
    intro y by'
    obtain ⟨a,d,rfl⟩ := t y by'
    have v := h a ⟨d,by'⟩
    exact mpG (mpG (mpG (carry (nec% (show mono D F → D a → P a →
      ∀ b, D b → F b = F a → P b from
      fun f z u b j e => (f b a j z e).symm ▸ u))) m) (k a d)) v
  exact mpG (carry (nec% (show (∀ y, B y → ∀ a, D a → F a = y → P a) →
    ∀ a, inverse D F B a → P a from fun v a t' => v _ t'.2 a t'.1 rfl))) (w Q l)

theorem pullPers (k : steady p D) (w : steady p B) : steady p (inverse D F B) :=
  fun a h => both (k a h.1) (w (F a) h.2)


variable (S : τ → τ → Prop) (L : (τ → Prop) → τ → Prop)
def mapRank (g p : Prop) := mapping (height g R K) (prec g R K) S L p
def inPlace (g p : Prop) (f : (σ → Prop) → τ → Prop) :=
  ∀ a, height g R K a → matchAt p (height g R K) (prec g R K) S L f a
def onto (g p : Prop) := coversD (height g R K) (mapRank R K S L g p) (height p S L)
def movable (g p : Prop) (Y : (σ → Prop) → Prop) :=
  later p (initial g R K Y ∧ steady p Y ∧ wi p Y)

theorem naturalMap (s : later p g) (h : active g R K) (j : active p S L) :
    later p (inPlace R K S L g p (mapRank R K S L g p)) := by
  have u := mpG (mpG (carry (nec% (heightLegal g R K))) (trueThere g)) (again h)
  have d : later p (steady p (height g R K)) :=
    mpG (carry (nec% (show later p g → steady p (height g R K) from
      fun t => relSteady t _ (persists g R K)))) (again s)
  exact matchThere _ _ S L j (relLegal s _ _ u) d

variable (f : (σ → Prop) → τ → Prop) (c : τ → Prop)
theorem naturalMono (u : p) (v : g) (h : active g R K) (e : inPlace R K S L g p f) :
    mono (height g R K) f :=
  faithful p _ _ S L f u e (linearOn g R K _ v (heightInitial g R K v h))

theorem naturalInitial (u : p) (v : g) (h : active g R K)
    (e : inPlace R K S L g p f) :
    initial g R K (inverse (height g R K) f (seg p S L c)) := by
  refine ⟨fun _ t => t.1.1,?_⟩
  intro a b x l
  have y := (heightInitial g R K v h).2 a b x.1 l
  have m := along p _ _ S L f u e y x.1 l
  exact ⟨y,(initialSeg p S L c).2 _ _ x.2 ⟨(e b y).1.1,m⟩⟩

theorem moveAt (u : p) (v : g) (h : active g R K)
    (e : inPlace R K S L g p f) (k : steady p (height g R K))
    (z : height p S L c) (m : later p (mono (height g R K) f))
    (t : coversD (height g R K) f (seg p S L c)) (j : active p S L) :
    initial g R K (inverse (height g R K) f (seg p S L c)) ∧
    steady p (inverse (height g R K) f (seg p S L c)) ∧
    wi p (inverse (height g R K) f (seg p S L c)) := by
  have a := (segmentData p S L c u j z).2
  exact ⟨naturalInitial R K S L f c u v h e,
    pullPers _ _ _ k a.1,pullWI _ _ _ m a.2 t k⟩

theorem canMove (u : p) (s : later p g) (h : active g R K) (j : active p S L)
    (e : later p (inPlace R K S L g p f)) (z : height p S L c)
    (t : coversD (height g R K) f (seg p S L c)) :
    movable R K g p (inverse (height g R K) f (seg p S L c)) := by
  have x : later p (active g R K) := carry (bare h)
  have k := relSteady s _ (persists g R K)
  have b := keepCover _ _ _ k (now u z.2) t
  have y : later p (steady p (height g R K)) :=
    mpG (carry (nec% (show later p g → steady p (height g R K) from
      fun i => relSteady i _ (persists g R K)))) (again s)
  have m : later p (mono (height g R K) f) :=
    mpG (mpG (mpG (mpG (carry (nec% (show p → g → active g R K →
      inPlace R K S L g p f → mono (height g R K) f from
      naturalMono R K S L f))) (trueThere p)) s) x) e
  exact mpG (mpG (mpG (mpG (mpG (mpG (mpG (mpG (mpG
    (carry (nec% (moveAt (g := g) (p := p) R K S L f c)))
    (trueThere p)) s) x) e) y) (persists p S L c z)) (again m)) b) (again j)


theorem firstGap (u : p) (j : active p S L)
    (e : inPlace R K S L g p f)
    (m : ¬coversD (height g R K) f (height p S L)) :
    ∃ b, height p S L b ∧ coversD (height g R K) f (seg p S L b) ∧
      ∀ a, height g R K a → seg p S L b (f a) := by
  let Y := fun b => height p S L b ∧ ¬∃ a, height g R K a ∧ f a = b
  have ex : ∃ b, Y b := by
    em_cases k : ∃ b, Y b
    · exact k
    · apply False.elim
      apply m
      intro b y
      em_cases t : ∃ a, height g R K a ∧ f a = b
      · exact t
      · exact False.elim (k ⟨b,y,t⟩)
  obtain ⟨d,hd⟩ := ex
  obtain ⟨b,r',k⟩ := woT _ _ (moves S p L) Y
    (fun _ y => now u y.1.1) d (now u hd.1.1) hd
  refine ⟨b,r'.1,?_,?_⟩
  · intro x t
    em_cases z : ∃ a, height g R K a ∧ f a = x
    · exact z
    · have w := (heightInitial p S L u j).2 b x r'.1 t
      exact False.elim (t.2.2 (k x ⟨w,z⟩))
  · intro a t
    have w := e a t
    have n : b ≠ f a := fun n => r'.2 ⟨a,t,n.symm⟩
    rcases linearOn p S L _ u (heightInitial p S L u j) b (f a) r'.1 w.1 n with l|l
    · obtain ⟨y,q',a'⟩ := (w.2 b).mpr l
      exact False.elim (r'.2 ⟨y,q'.2.1,a'⟩)
    · exact l

theorem upgrade (u : p) (s : later p g) (h : active g R K) (j : active p S L)
    (m : ¬onto R K S L g p) :
    ∃ Z, movable R K g p Z ∧ ∀ a, height g R K a ↔ Z a := by
  have e := naturalMap R K S L s h j
  obtain ⟨b,x,z,y⟩ := firstGap R K S L _ u j (now u e) m
  exact ⟨_,canMove R K S L _ b u s h j e x z,fun a => ⟨fun w => ⟨w,y a w⟩, fun w => w.1⟩⟩

theorem isEmbedding (u : p) (s : later p g) (h : active g R K) (j : active p S L) :
    mono (height g R K) (mapRank R K S L g p) ∧
    ∀ a b, height g R K a → height g R K b →
      (lt a b ↔ lt (mapRank R K S L g p a) (mapRank R K S L g p b)) := by
  let F := mapRank R K S L g p
  have e := now u (naturalMap R K S L s h j)
  have l := naturalMono R K S L F u (now u s) h e
  refine ⟨l,?_⟩
  intro a b x y
  constructor
  · exact fun k => along p _ _ S L F u e x y ⟨x.1,k⟩
  · intro k
    obtain ⟨z,d,t⟩ := ((e b y).2 _).mpr ⟨(e a x).1.1,k⟩
    exact (l z a d.2.1 x t) ▸ d.2.2.2

#classicism_check narrow relSteady relWI weakerLegal relLegal matchPoint matchThere keepCover pullWI pullPers naturalMap naturalMono naturalInitial moveAt canMove firstGap upgrade isEmbedding
#classicism_types narrow relSteady relWI weakerLegal relLegal matchPoint matchThere keepCover pullWI pullPers naturalMap naturalMono naturalInitial moveAt canMove firstGap upgrade isEmbedding
end Classicism.GuardCompare
