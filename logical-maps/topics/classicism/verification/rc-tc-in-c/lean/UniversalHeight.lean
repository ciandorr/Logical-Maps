import Heights
import FutureRec
namespace Classicism.UniversalHeight
open PersistentChain FutureRec Heights
set_option linter.unusedSectionVars false
variable {σ α : Type} [Ty σ] [Ty α]

variable (g : Prop) (D : α → Prop) (r : α → α → Prop)
def cut (a b : α) := g ∧ D b ∧ r b a
def dep (b a : α) := cut g D r a b
def lower (J : α → Prop) := ∀ a, J a → ∀ b, D b → r b a → J b
def legal := internalWF r D ∧
  (∀ a, D a → steady g (cut g D r a) ∧ wi g (cut g D r a) ∧ lower D r (cut g D r a))
def stable := later g (legal g D r ∧ steady g D ∧ wi g D)
theorem accessibleIn (h : legal g D r) : ∀ a, D a → accessible (dep g D r) a := by
  apply h.1 (accessible (dep g D r))
  intro a da ih
  apply accProgress
  have k := (h.2 a da).2.1 (accessible (dep g D r)) (fun b p => carry (modal_four _ (ih b p.2.2)))
  exact modal_K _ _ (nec% (show (g → ∀ b, cut g D r a b → accessible (dep g D r) b) →
    ∀ b, dep g D r b a → accessible (dep g D r) b from fun j b t => j t.1 b t)) k

theorem allIn (l : later g (legal g D r)) : inductionOn (dep g D r) := by
  intro P h a
  have v := mpG (mpG (carry (nec% (show legal g D r → progressive (dep g D r) P →
    ∀ b, D b → P b from fun u w b t => accAt _ P w b (accessibleIn g D r u b t)))) l)
    (carry (modal_four _ h))
  exact box_elim h a (modal_K _ _ (nec% (show (g → ∀ b, D b → P b) →
    ∀ b, dep g D r b a → P b from fun k b t => k t.1 b t.2.1)) v)

theorem useEverywhere (l : later g (legal g D r)) : □ (inductionOn (dep g D r)) :=
  modal_K _ _ (nec% (allIn g D r)) (bare l)

variable (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
variable (H J : α → σ → Prop) (Y : α → Prop)
def imageD (a : σ → Prop) := ∃ b, Y b ∧ H b = a

theorem steadyImage (h : steady g Y) : steady g (imageD H Y) := by
  rintro a ⟨b,t,rfl⟩
  exact mpG (carry (nec% (show Y b → imageD H Y (H b) from fun z => ⟨b,z,rfl⟩))) (h b t)

theorem wiImage (h : wi g Y) : wi g (imageD H Y) := by
  intro P k
  have v := h (fun b => P (H b)) (fun b t => k (H b) ⟨b,t,rfl⟩)
  exact mpG (carry (nec% (show (∀ b, Y b → P (H b)) → ∀ a, imageD H Y a → P a from
    fun f _ t => t.elim fun b s => s.2 ▸ f b s.1))) v

def mapStep (a : α) := sumCut g R K (imageD H (cut g D r a))
theorem cutsEqual (a : α) (k : ∀ b, dep g D r b a → H b = J b) :
    ∀ z, imageD H (cut g D r a) z ↔ imageD J (cut g D r a) z := by
  intro z
  constructor
  · rintro ⟨b,t,v⟩
    exact ⟨b,t,(k b t).symm.trans v⟩
  · rintro ⟨b,t,v⟩
    exact ⟨b,t,(k b t).trans v⟩

theorem stepLocal : localAt (dep g D r) (mapStep g D r R K) := by
  intro X V a t
  exact congrArg (sumCut g R K)
    (intensionality _ _ (modal_K _ _ (nec% (cutsEqual g D r X V a)) t))

theorem makeMap (l : later g (legal g D r)) :
    ∃ F, ∀ a, F a = mapStep g D r R K F a :=
  ⟨_, recursive _ _ (useEverywhere g D r l) (nec% (stepLocal g D r R K))⟩

def matchAt (a : α) :=
  height g R K (H a) ∧
  ∀ b, imageD H (cut g D r a) b ↔ seg g R K (H a) b

theorem imageGood (d : lower D r Y) (k : steady g Y) (w : wi g Y)
    (v : ∀ a, Y a → matchAt g D r R K H a) :
    initial g R K (imageD H Y) ∧ steady g (imageD H Y) ∧ wi g (imageD H Y) := by
  refine ⟨⟨?_,?_⟩,steadyImage g H Y k,wiImage g H Y w⟩
  · rintro _ ⟨a,t,rfl⟩
    exact (v a t).1.1
  · rintro _ b ⟨a,t,rfl⟩ m
    obtain ⟨c,u,p⟩ := ((v a t).2 b).mpr m
    exact ⟨c,d a t c u.2.1 u.2.2,p⟩

theorem descend (l : legal g D r) (a : α) (t : D a) :
    (∀ b, cut g D r a b → matchAt g D r R K H b) →
    initial g R K (imageD H (cut g D r a)) ∧ steady g (imageD H (cut g D r a)) ∧
      wi g (imageD H (cut g D r a)) :=
  imageGood g D r R K H _ (l.2 a t).2.2 (l.2 a t).1 (l.2 a t).2.1

theorem matchAll (u : g) (s : active g R K) (l : later g (legal g D r))
    (k : steady g D) (eq : ∀ a, H a = mapStep g D r R K H a) :
    ∀ a, D a → later g (matchAt g D r R K H a) := by
  apply (now u l).1 (fun a => later g (matchAt g D r R K H a))
  intro a t ih
  have v := ((now u l).2 a t).2.1 (matchAt g D r R K H)
    (fun b w => ih b w.2.2)
  let Z := imageD H (cut g D r a)
  have c : closedCut g R K Z :=
    mpG (mpG (mpG (carry (nec% (show legal g D r → D a →
      (∀ b, cut g D r a b → matchAt g D r R K H b) →
      initial g R K Z ∧ steady g Z ∧ wi g Z from
      fun h => descend g D r R K H h a))) l) (k a t)) v
  unfold matchAt
  rw [eq a]
  exact both (persists g R K _ (sumHeight g R K Z c s))
    (mpG (mpG (mpG (carry (nec% (sumSegment g R K Z))) (trueThere g)) (again c)) s)


theorem closeWhole (k : legal g D r ∧ steady g D ∧ wi g D) :
    (∀ b, D b → matchAt g D r R K H b) →
      initial g R K (imageD H D) ∧ steady g (imageD H D) ∧ wi g (imageD H D) :=
  imageGood g D r R K H _ (fun _ _ _ h _ => h) k.2.1 k.2.2

theorem universal (u : g) (s : active g R K) (h : stable g D r) :
    ∃ F : α → σ → Prop, ∃ c, height g R K c ∧
      later g (∀ a, D a → matchAt g D r R K F a) ∧
      later g (∀ x, imageD F D x ↔ seg g R K c x) := by
  have l : later g (legal g D r) :=
    mpG (carry (nec% (show legal g D r ∧ steady g D ∧ wi g D → legal g D r from
      fun k => k.1))) h
  obtain ⟨F,f⟩ := makeMap g D r R K l
  have w := (now u h).2
  have v := w.2 _ (matchAll g D r R K F u s l w.1 f)
  have k : closedCut g R K (imageD F D) :=
    mpG (mpG (carry (nec% (closeWhole g D r R K F))) h) v
  exact ⟨F,_,sumHeight g R K _ k s,v,
    mpG (mpG (mpG (carry (nec% (sumSegment g R K (imageD F D)))) (trueThere g))
      (again k)) s⟩

theorem along (u : g) (m : ∀ a, D a → matchAt g D r R K H a) {a b}
    (x : D a) (y : D b) (t : r a b) : lt (H a) (H b) :=
  (((m b y).2 _).mp ⟨a,⟨u,x,t⟩,rfl⟩).2

theorem faithful (u : g) (m : ∀ a, D a → matchAt g D r R K H a) (l : Chain r D)
    (a b : α) (x : D a) (y : D b) (e : H a = H b) : a = b := by
  em_cases h : a = b
  · exact h
  · rcases l a b x y h with p|p
    · have t := along g D r R K H u m x y p
      rw [e] at t
      exact False.elim (t.2 (refl _))
    · have t := along g D r R K H u m y x p
      rw [e] at t
      exact False.elim (t.2 (refl _))

theorem exactCopy (u : g) (s : active g R K) (h : stable g D r) (l : Chain r D) :
    ∃ F : α → σ → Prop, ∃ c, height g R K c ∧
      (∀ a b, D a → D b → F a = F b → a = b) ∧
      (∀ a b, D a → D b → (r a b ↔ lt (F a) (F b))) ∧
      ∀ x, (∃ a, D a ∧ F a = x) ↔ seg g R K c x := by
  obtain ⟨F,c,v,t,k⟩ := universal g D r R K u s h
  have m := now u t
  have f := faithful g D r R K F u m l
  refine ⟨F,c,v,f,?_,now u k⟩
  intro a b x y
  refine ⟨along g D r R K F u m x y,?_⟩
  intro p
  obtain ⟨z,d,w⟩ := ((m b y).2 _).mpr ⟨(m a x).1.1,p⟩
  exact (f z a d.2.1 x w) ▸ d.2.2

def prec (b a : σ → Prop) := seg g R K a b

theorem preceding (u : g) (s : active g R K) (Z : (σ → Prop) → Prop)
    (z : later g (initial g R K Z ∧ steady g Z)) (k : ∀ b, Z b → height g R K b)
    (b : σ → Prop) (t : Z b) :
    steady g (cut g Z (prec g R K) b) ∧ wi g (cut g Z (prec g R K) b) ∧ lower Z (prec g R K) (cut g Z (prec g R K) b) := by
  have w := k b t
  have v : later g (∀ d, seg g R K b d ↔ cut g Z (prec g R K) b d) := by
    have y := (now u z).2 b t
    exact mpG (mpG (mpG (carry (nec% (show g → initial g R K Z ∧ steady g Z → Z b →
      ∀ d, seg g R K b d ↔ cut g Z (prec g R K) b d from fun o h v d =>
        ⟨fun f => ⟨o,h.1.2 b d v f,f⟩,fun e => e.2.2⟩)))
      (trueThere g)) z) y
  refine ⟨?_,wiReplace g _ _ u v (now u w.2),?_⟩
  · intro d e
    have m := segSteady g R K u s b w.1 d ((now u v d).mpr e)
    exact mpG (mpG (carry (nec% (show (∀ a, seg g R K b a ↔ cut g Z (prec g R K) b a) →
      seg g R K b d → cut g Z (prec g R K) b d from fun j => (j d).mp))) v) m
  · intro d e a j p
    exact ⟨u,j,p.1,trans p.2.1 e.2.2.2.1,fun t' => p.2.2 (trans e.2.2.2.1 t')⟩


variable (Z : (σ → Prop) → Prop)
theorem subsetWF (u : g) (k : initial g R K Z) :
    internalWF (prec g R K) Z := by
  intro P h a t
  em_cases m : P a
  · exact m
  · let X := fun x => Z x ∧ ¬P x
    have x : X a := ⟨t,m⟩
    obtain ⟨b,v,l⟩ := woT _ _ (moves R g K) X (fun y p => now u (k.1 y p.1))
      a (now u (k.1 a t)) x
    apply False.elim
    apply v.2
    apply h b v.1
    intro y w
    em_cases p : P y
    · exact p
    · exact False.elim (w.2.2 (l y ⟨k.2 b y v.1 w,p⟩))

theorem initialSeg (a : σ → Prop) : initial g R K (seg g R K a) := by
  refine ⟨fun _ t => t.1,?_⟩
  intro b d t v
  exact ⟨v.1,trans v.2.1 t.2.1,fun l => v.2.2 (trans t.2.1 l)⟩

theorem linearOn (u : g) (j : initial g R K Z) : Chain (prec g R K) Z := by
  intro a b x y n
  rcases linear g R K u (j.1 a x) (j.1 b y) with v|v
  · exact Or.inl ⟨j.1 a x,v,fun t => n (anti v t)⟩
  · exact Or.inr ⟨j.1 b y,v,fun t => n (anti t v)⟩

theorem segmentData (a : σ → Prop) (u : g) (s : active g R K) (h : height g R K a) :
    legal g (seg g R K a) (prec g R K) ∧
      steady g (seg g R K a) ∧ wi g (seg g R K a) := by
  have p := segSteady g R K u s a h.1
  refine ⟨⟨subsetWF g R K _ u (initialSeg g R K a),?_⟩,p,now u h.2⟩
  have w := mpG (mpG (mpG (carry (nec% (segSteady g R K · · a ·)))
    (trueThere g)) (again s)) (again h.1)
  exact preceding g R K u s _ (both (carry (nec% (initialSeg g R K a))) w)
    (fun b z => (heightInitial g R K u s).2 a b h z)

theorem stableSegment (a : σ → Prop) (s : active g R K) (h : height g R K a) :
    stable g (seg g R K a) (prec g R K) :=
  mpG (mpG (mpG (carry (nec% (segmentData g R K a))) (trueThere g))
    (again s)) (persists g R K a h)

theorem heightLegal (u : g) (s : active g R K) :
    legal g (height g R K) (prec g R K) := by
  have h := heightInitial g R K u s
  have v := mpG (mpG (carry (nec% (heightInitial g R K))) (trueThere g)) (again s)
  exact ⟨subsetWF g R K _ u h, preceding g R K u s _
    (both v (carry (nec% (persists g R K)))) (fun _ t => t)⟩

theorem heightAccessible (u : g) (s : active g R K) :
    ∀ a, height g R K a → accessible (dep g (height g R K) (prec g R K)) a :=
  accessibleIn g _ _ (heightLegal g R K u s)

#classicism_check accessibleIn allIn useEverywhere steadyImage wiImage cutsEqual stepLocal makeMap imageGood descend matchAll closeWhole universal along faithful exactCopy preceding subsetWF initialSeg linearOn segmentData stableSegment heightLegal heightAccessible
#classicism_types accessibleIn allIn useEverywhere steadyImage wiImage cutsEqual stepLocal makeMap imageGood descend matchAll closeWhole universal along faithful exactCopy preceding subsetWF initialSeg linearOn segmentData stableSegment heightLegal heightAccessible
end Classicism.UniversalHeight
