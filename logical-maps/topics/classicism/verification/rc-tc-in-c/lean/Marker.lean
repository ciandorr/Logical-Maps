import OrdinaryStage

namespace Classicism.Marker
open PersistentChain Simultaneous Heights OrdinaryStage
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g : Prop) (R : σ → σ → Prop)
abbrev Test (σ : Type) := (σ → Prop) → Prop
abbrev Action (σ : Type) := (σ → Prop) → σ → Prop
variable (K : Action σ) (a : Stage σ)
def works := equivR R ∧ chooses R K ∧ ¬TCFor R
def variant (P : Test σ) : Action σ := fun B x =>
  (P B ∧ K B x) ∨ (¬P B ∧ K (part R K a) x)
def agreed (P : Test σ) := part R (variant R K a P) a = part R K a
def holds (B : σ → Prop) := g ∧ ∀ P, agreed R K a P → P B
def common (d : Stage σ) :=
  agrees R (variant R K a) (fun _ => K) (agreed R K a) d

theorem outside (w : works R K) (b : σ → Prop) (p : PT R b) :
    ∃ x, K b x ∧ (∀ y, K b y → y = x) ∧ ¬hit R b x := by
  obtain ⟨x,t,k,r⟩ := w.2.1 b
  rcases r with f|n
  · apply False.elim
    apply w.2.2
    refine ⟨b,?_⟩
    intro z
    obtain ⟨y,h,s⟩ := f z
    have t' := (s y).mp (w.1.1 y)
    refine ⟨y,t',h,?_⟩
    rintro v ⟨u,j⟩
    have e := w.1.2.2 y z v (w.1.2.1 _ _ t') u
    exact p y v h j (fun i =>
      ⟨w.1.2.2 _ _ _ (w.1.2.1 _ _ e),w.1.2.2 _ _ _ e⟩)
  · exact ⟨x,t,k,n⟩

theorem prefer (P : Test σ) (B : σ → Prop) (h : ¬P B) (x : σ) :
    variant R K a P B x ↔ K (part R K a) x :=
  ⟨fun z => z.elim (fun r => False.elim (h r.1)) And.right,fun z => Or.inr ⟨h,z⟩⟩

theorem respect (P : Test σ) (B : σ → Prop) (h : P B) (x : σ) :
    variant R K a P B x ↔ K B x :=
  ⟨fun z => z.elim And.right (fun r => False.elim (r.1 h)),fun z => Or.inl ⟨h,z⟩⟩

theorem insert (w : works R K) (p : good g a) (u : g) (d : Stage σ)
    (t : sub d a) (P : Test σ)
    (e : part R (variant R K a P) d = part R K d)
    (n : ¬P (part R K d)) :
    ∃ x, part R (variant R K a P) (advance g d) x ∧ ¬part R K a x := by
  obtain ⟨x,k,j,v⟩ := outside R K w _ (p.1 R K)
  refine ⟨x,?_,fun i => v ⟨x,i,fun _ => Iff.rfl⟩⟩
  apply (restrictStep R (variant R K a P) g d x).mpr
  rw [e]
  refine Or.inr ⟨u,(prefer R K a P _ n x).mpr k,
    fun y h => j y ((prefer R K a P _ n y).mp h),?_⟩
  rintro ⟨y,h,q⟩
  exact v ⟨y,t _ h,q⟩

theorem detected (w : works R K) (p : good g a) (u : g) (d : Stage σ)
    (t : sub d a) (v : sub (advance g d) a) (P : Test σ)
    (e : part R (variant R K a P) d = part R K d)
    (h : agreed R K a P) : P (part R K d) := by
  em_cases m : P (part R K d)
  · exact m
  · obtain ⟨x,b,c⟩ := insert g R K a w p u d t P e m
    have j : part R (variant R K a P) a x := v _ b
    exact False.elim (c ((Iff.of_eq (congrFun h x)).mp j))

theorem sameStep (P : Test σ) (d : Stage σ)
    (e : part R (variant R K a P) d = part R K d)
    (k : g → P (part R K d)) :
    ∀ x, part R (variant R K a P) (advance g d) x ↔ part R K (advance g d) x := by
  intro x
  apply (restrictStep R (variant R K a P) g d x).trans
  apply Iff.trans _ (restrictStep R K g d x).symm
  rw [e]
  constructor
  · rintro (b|⟨u,h,j,v⟩)
    · exact Or.inl b
    · exact Or.inr ⟨u,(respect R K a P _ (k u) x).mp h,
        fun y t => j y ((respect R K a P _ (k u) y).mpr t),v⟩
  · rintro (b|⟨u,h,j,v⟩)
    · exact Or.inl b
    · exact Or.inr ⟨u,(respect R K a P _ (k u) x).mpr h,
        fun y t => j y ((respect R K a P _ (k u) y).mp t),v⟩

theorem equalInputs (d : Stage σ) (q : □ (common R K a d)) (P : Test σ)
    (h : agreed R K a P) :
    part R (variant R K a P) d = part R K d :=
  intensify R (variant R K a) (fun _ => K) (agreed R K a) d q P
    (necessity_of_identity _ _ h)

theorem pass (d : Stage σ) (w : g → works R K) (p : good g a)
    (t : sub d a) (v : sub (advance g d) a) (q : □ (common R K a d)) :
    common R K a (advance g d) ∧ (g → holds g R K a (part R K d)) := by
  have b : ∀ P, agreed R K a P → g → P (part R K d) :=
    fun P h u => detected g R K a (w u) p u d t v P (equalInputs R K a d q P h) h
  exact ⟨fun P h => sameStep g R K a P d (equalInputs R K a d q P h) (b P h),
    fun u => ⟨u,fun P h => b P h u⟩⟩

theorem carryStep (d : Stage σ) (w : later g (works R K)) (p : dom g a)
    (t : le d a) (v : le (advance g d) a) (q : □ (common R K a d)) :
    □ (common R K a (advance g d)) ∧ later g (holds g R K a (part R K d)) := by
  have l := modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
    (modal_K _ _ (nec% (pass g R K a d)) w) p) t) v) (modal_four _ q)
  exact (Iff.of_eq (box_and_eq _ _)).mp l

def earlier (B : σ → Prop) := ∃ d, stage g d ∧ lt d a ∧ B = part R K d
theorem prior (p : stage g a) (w : later g (works R K)) :
    AtomicJoin.upperAt g (earlier g R K a) (holds g R K a) := by
  let V := fun d => lt d a →
    □ (common R K a (advance g d)) ∧ later g (holds g R K a (part R K d))
  have j : ∀ d, stage g d → V d := by
    apply inductionStage g V
    intro d h m t
    apply carryStep g R K a d w (insideStage g p) t.1 (belowStep g h p t)
    apply past g R (variant R K a) (fun _ => K) (agreed R K a) d h
    intro c b i
    exact (m c b i ⟨trans i.1 t.1,fun e => t.2 (trans e i.1)⟩).1
  rintro _ ⟨d,k,t,rfl⟩
  exact (j d k t).2

theorem singleStep (P : Test σ) (d : Stage σ)
    (e : part R (variant R K a P) d = part R K d)
    (k : later g (P (part R K d))) :
    part R (variant R K a P) (advance g d) = part R K (advance g d) :=
  intensionality _ _ (modal_K _ _ (modal_K _ _ (nec% (sameStep g R K a P d))
    (necessity_of_identity _ _ e)) k)

theorem follow (P : Test σ) (d : Stage σ) (t : stage g d)
    (h : ∀ c, stage g c → lt c d → later g (P (part R K c))) :
    part R (variant R K a P) d = part R K d := by
  let V := fun z => (∀ c, stage g c → lt c z → later g (P (part R K c))) →
    part R (variant R K a P) z = part R K z
  suffices ∀ z, stage g z → V z from this d t h
  apply inductionStage g V
  intro z p m l
  apply singlePast g R _ _ z p
  intro c b i
  apply singleStep g R K a P c _ (l c b i)
  exact m c b i (fun r u j => l r u ⟨trans j.1 i.1,fun e => i.2 (trans e j.1)⟩)

theorem bounded (p : stage g a) (P : Test σ)
    (h : AtomicJoin.upperAt g (earlier g R K a) P) :
    agreed R K a P :=
  follow g R K a P a p (fun c q i => h _ ⟨c,q,i,rfl⟩)

theorem history (p : stage g a) (w : later g (works R K)) :
    AtomicJoin.hull g (earlier g R K a) (holds g R K a) := by
  refine ⟨prior g R K a p w,?_⟩
  intro P h
  exact modal_K _ _ (nec% (show agreed R K a P → sub (holds g R K a) P from
    fun e _ l => l.2 P e)) (necessity_of_identity _ _ (bounded g R K a p P h))

theorem recognition (p : stage g a) (w : later g (works R K)) (P : Test σ) :
    agreed R K a P ↔ AtomicJoin.upperAt g (earlier g R K a) P := by
  refine ⟨?_,bounded g R K a p P⟩
  intro e B q
  exact mpG (carry (modal_K _ _ (nec% (show agreed R K a P →
    holds g R K a B → P B from fun j z => z.2 P j)) (necessity_of_identity _ _ e)))
    (prior g R K a p w B q)

#classicism_check outside prefer respect insert detected sameStep equalInputs pass carryStep prior singleStep follow bounded history recognition
#classicism_types outside prefer respect insert detected sameStep equalInputs pass carryStep prior singleStep follow bounded history recognition
end Classicism.Marker
