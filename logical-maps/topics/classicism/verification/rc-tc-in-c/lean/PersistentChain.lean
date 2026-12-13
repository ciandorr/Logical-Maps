import Classicism.Tools.Check
import Classicism.Tools.TypeSystem
import Classicism.Background.Necessity

/- The ordinary tower with only existing suprema, and its persistent part.
   The order here is necessary inclusion. No use of choice in this section. -/
namespace Classicism.PersistentChain

variable {σ : Type} [Ty σ]
set_option linter.unusedSectionVars false
def sub (x y : (σ → Prop)) : Prop := ∀ i, x i → y i
def le (x y : (σ → Prop)) : Prop := □ (sub x y)
def lt (x y : (σ → Prop)) : Prop := le x y ∧ ¬ le y x

theorem refl (x : (σ → Prop)) : le x x := nec% (show sub x x from fun _ h => h)
theorem trans {x y z : (σ → Prop)} (h : le x y) (k : le y z) : le x z :=
  modal_K _ _ (modal_K _ _ (nec% (show sub x y → sub y z → sub x z from
    fun a b i hi => b i (a i hi))) h) k
theorem anti {x y : (σ → Prop)} (h : le x y) (k : le y x) : x = y :=
  intensionality x y (modal_K _ _ (modal_K _ _ (nec% (show sub x y → sub y x →
    (∀ i, x i ↔ y i) from fun a b i => ⟨a i,b i⟩)) h) k)

variable (X : (σ → Prop) → Prop) (f : (σ → Prop) → (σ → Prop))
def Steps : Prop := ∀ a, X a → X (f a) ∧ le a (f a)
def Lub (Z : (σ → Prop) → Prop) (s : (σ → Prop)) : Prop :=
  X s ∧ (∀ a, Z a → le a s) ∧ ∀ b, X b → (∀ a, Z a → le a b) → le s b
def Closed (Y : (σ → Prop) → Prop) : Prop :=
  (∀ a, Y a → Y (f a)) ∧ ∀ (Z : (σ → Prop) → Prop) s, (∀ z, Z z → Y z) → Lub X Z s → Y s
def T (a : (σ → Prop)) : Prop := ∀ Y, Closed X f Y → Y a
def M (a : (σ → Prop)) : Prop := □ (T X f a)

theorem inside (h : Steps X f) {a} (ha : T X f a) : X a :=
  ha X ⟨fun z hz => (h z hz).1,fun _ _ _ l => l.1⟩
theorem stepT (a : (σ → Prop)) (ha : T X f a) : T X f (f a) :=
  fun Y h => h.1 a (ha Y h)
theorem limitT (Z : (σ → Prop) → Prop) (s : (σ → Prop)) (hz : ∀ z, Z z → T X f z)
    (l : Lub X Z s) : T X f s :=
  fun Y h => h.2 Z s (fun z H => hz z H Y h) l

def Pivot (a : (σ → Prop)) : Prop := T X f a ∧ ∀ b, T X f b → lt b a → le (f b) a

theorem splitTower (h : Steps X f) {a b} (ha : Pivot X f a) (hb : T X f b) :
    le b a ∨ le (f a) b := by
  let Y := fun z => T X f z ∧ (le z a ∨ le (f a) z)
  suffices Closed X f Y from (show Y b from hb Y this).2
  constructor
  · rintro z ⟨hz,hza|haz⟩
    · refine ⟨stepT X f _ hz, ?_⟩
      em_cases k : le a z
      · exact Or.inr (by rw [anti hza k]; exact refl _)
      · exact Or.inl (ha.2 z hz ⟨hza,k⟩)
    · exact ⟨stepT X f _ hz,Or.inr (trans haz (h z (inside X f h hz)).2)⟩
  · intro Z s H l
    refine ⟨limitT X f Z s (fun z hz => (H z hz).1) l, ?_⟩
    em_cases k : le (f a) s
    · exact Or.inr k
    · exact Or.inl (l.2.2 a (inside X f h ha.1) (fun z hz =>
        (H z hz).2.elim id fun w => False.elim (k (trans w (l.2.1 z hz)))))

theorem pivots (h : Steps X f) {a} (ha : T X f a) : Pivot X f a := by
  apply ha (Pivot X f)
  constructor
  · intro z hz
    refine ⟨stepT X f z hz.1, ?_⟩
    intro b hb t
    have k := (splitTower X f h hz hb).elim id (fun m => False.elim (t.2 m))
    em_cases u : le z b
    · rw [anti k u]; exact refl _
    · exact trans (hz.2 b hb ⟨k,u⟩) (h z (inside X f h hz.1)).2
  · intro Z s H l
    refine ⟨limitT X f Z s (fun z hz => (H z hz).1) l, ?_⟩
    intro b hb t
    em_cases k : le (f b) s
    · exact k
    · apply False.elim
      apply t.2
      apply l.2.2 b (inside X f h hb)
      intro z hz
      have p := H z hz
      em_cases v : le z b
      · exact v
      · have w := (splitTower X f h p hb).elim id
          (fun m => False.elim (v (trans (h z (inside X f h p.1)).2 m)))
        exact False.elim (k (trans (p.2 b hb ⟨w,v⟩) (l.2.1 z hz)))

theorem linearT (h : Steps X f) {a b} (ha : T X f a) (hb : T X f b) :
    le a b ∨ le b a :=
  (splitTower X f h (pivots X f h hb) ha).imp id (trans (h b (inside X f h hb)).2)

theorem linearM (h : Steps X f) {a b} (ha : M X f a) (hb : M X f b) :
    le a b ∨ le b a := linearT X f h (box_elim ha) (box_elim hb)

theorem stepM (a : (σ → Prop)) (ha : M X f a) : M X f (f a) :=
  modal_K _ _ (nec% (stepT X f a)) ha

theorem limitM (s : (σ → Prop)) (l : □ (Lub X (M X f) s)) : M X f s :=
  modal_K _ _ (nec% (limitT X f (M X f) s (fun _ hz => box_elim hz))) l

def J (i : σ) : Prop := ∃ a, M X f a ∧ a i
theorem upper (a : (σ → Prop)) (ha : M X f a) : le a (J X f) :=
  modal_K _ _ (nec% (show M X f a → sub a (J X f) from
    fun h _ hi => ⟨a,h,hi⟩)) (modal_four _ ha)
theorem fixed (h : Steps X f) (l : □ (Lub X (M X f) (J X f))) :
    X (J X f) ∧ f (J X f) = J X f := by
  have m := limitM X f _ l
  have j := (box_elim l).1
  exact ⟨j, anti (upper X f _ (stepM X f _ m)) (h _ j).2⟩

/- No assumptions on R below until the last theorem. -/
variable (R : σ → σ → Prop) (g : Prop) (K : (σ → Prop) → σ → Prop)
def Q (x y : σ) := ∀ z, R x z ↔ R y z
def PT (b : σ → Prop) := ∀ x y, b x → b y → Q R x y → x = y
def hit (b : σ → Prop) (x : σ) := ∃ y, b y ∧ Q R y x
def full (b : σ → Prop) := ∀ x, hit R b x
def cand (b : σ → Prop) := □ (PT R b ∧ ∀ x, b x → g)
def extra (b : σ → Prop) (x : σ) :=
  g ∧ K b x ∧ (∀ y, K b y → y = x) ∧ ¬hit R b x
def nextStep (b : σ → Prop) := fun x => b x ∨ extra R g K b x
theorem valid (b : σ → Prop) :
    (PT R b ∧ ∀ x, b x → g) →
    PT R (nextStep R g K b) ∧ ∀ x, nextStep R g K b x → g := by
  rintro ⟨p,s⟩
  constructor
  · intro x y hx hy hxy
    rcases hx with bx|dx <;> rcases hy with by'|dy
    · exact p _ _ bx by' hxy
    · exact False.elim (dy.2.2.2 ⟨x,bx,hxy⟩)
    · exact False.elim (dx.2.2.2 ⟨y,by',fun z => (hxy z).symm⟩)
    · exact dy.2.2.1 x dx.2.1
  · intro x h
    exact h.elim (s x) (fun d => d.1)

theorem moves : Steps (cand R g) (nextStep R g K) :=
  fun b h => ⟨modal_K _ _ (nec% (valid R g K b)) h,
    nec% (show sub b (nextStep R g K b) from fun _ hb => Or.inl hb)⟩

def levels := M (cand R g) (nextStep R g K)
def total := J (cand R g) (nextStep R g K)

theorem levels_linear {a b} (ha : levels R g K a) (hb : levels R g K b) :
    le a b ∨ le b a := linearM _ _ (moves R g K) ha hb

theorem total_ok : PT R (total R g K) ∧ ∀ x, total R g K x → g := by
  constructor
  · rintro x y ⟨a,ha,ax⟩ ⟨b,hb,by'⟩ q
    rcases levels_linear R g K ha hb with k|k
    · exact (box_elim (inside _ _ (moves R g K) (box_elim hb))).1
        _ _ (box_elim k _ ax) by' q
    · exact (box_elim (inside _ _ (moves R g K) (box_elim ha))).1
        _ _ ax (box_elim k _ by') q
  · rintro x ⟨a,ha,ax⟩
    exact (box_elim (inside _ _ (moves R g K) (box_elim ha))).2 x ax

def bound (u : σ → Prop) := ∀ b, levels R g K b → le b u
def collect := ∀ u, cand R g u → bound R g K u → le (total R g K) u
theorem lub_of_collect : collect R g K →
    Lub (cand R g) (levels R g K) (total R g K) :=
  fun c => ⟨nec% (total_ok R g K),upper _ _,c⟩

def wanted (b : σ → Prop) (x : σ) := full R b ∨ ¬hit R b x
def chooses := ∀ b, ∃ x, K b x ∧ (∀ y, K b y → y = x) ∧ wanted R b x
def RCAt (α : Type) := ∀ U : (α → Prop) → α → Prop, (∀ b, ∃ x, U b x) →
  ∃ S : (α → Prop) → α → Prop, ∀ b, ∃ x, S b x ∧ (∀ y, S b y → y = x) ∧ U b x

theorem getChoice (nonempty : ∃ x : σ, x = x) (rc : RCAt σ) : ∃ K, chooses R K := by
  apply rc (wanted R)
  intro b
  em_cases h : ∃ x, ¬hit R b x
  · exact h.elim fun x hx => ⟨x,Or.inr hx⟩
  · have a : full R b := by
      intro x
      em_cases hx : hit R b x
      · exact hx
      · exact False.elim (h ⟨x,hx⟩)
    exact nonempty.elim fun x _ => ⟨x,Or.inl a⟩

theorem filled (hg : g) (h : chooses R K) (c : □ (collect R g K)) :
    PT R (total R g K) ∧ full R (total R g K) := by
  have j := (fixed _ _ (moves R g K)
    (modal_K _ _ (nec% (lub_of_collect R g K)) c)).2
  refine ⟨(total_ok R g K).1, ?_⟩
  obtain ⟨x,k,u,w⟩ := h (total R g K)
  rcases w with a|nh
  · exact a
  · have b : nextStep R g K (total R g K) x := Or.inr ⟨hg,k,u,nh⟩
    change nextStep R g K (total R g K) = total R g K at j
    rw [j] at b
    exact False.elim (nh ⟨x,b,fun _ => Iff.rfl⟩)

def equivR := (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧
    (∀ x y z, R x y → R y z → R x z)
def TCFor : Prop :=
  ∃ B : σ → Prop, ∀ x, ∃ y, R x y ∧ B y ∧ ∀ z, R x z ∧ B z → y = z

theorem tcOfChosen (e : equivR R) (hg : g) (h : chooses R K)
    (c : □ (collect R g K)) : TCFor R := by
  have same : ∀ x y, R x y → Q R x y :=
    fun x y r z => ⟨e.2.2 y x z (e.2.1 _ _ r),e.2.2 x y z r⟩
  obtain ⟨p,t⟩ := filled R g K hg h c
  refine ⟨total R g K,?_⟩
  intro x
  obtain ⟨y,by',q⟩ := t x
  have r := (q y).mp (e.1 y)
  exact ⟨y,r,by',fun z hz =>
    p y z by' hz.2 (same y z (e.2.2 y x z (e.2.1 x y r) hz.1))⟩

theorem rc_with_collection (nonempty : ∃ x : σ, x = x) (e : equivR R) (rc : RCAt σ)
    (C : ∀ S, chooses R S → ∃ p, p ∧ □ (collect R p S)) : TCFor R := by
  obtain ⟨S,h⟩ := getChoice R nonempty rc
  obtain ⟨p,hp,c⟩ := C S h
  exact tcOfChosen R p S e hp h c
#print axioms rc_with_collection

/- The strong order claim is always internal to the current domains. -/
def MinAt (Y : (σ → Prop) → Prop) (s : σ → Prop) :=
  ∃ b, Y b ∧ le b s ∧ ∀ c, Y c → le c s → le b c

theorem woT (h : Steps X f) (Y : (σ → Prop) → Prop) (y : ∀ z, Y z → T X f z)
    (a : σ → Prop) (ha : T X f a) (ya : Y a) :
    ∃ b, Y b ∧ ∀ c, Y c → le b c := by
  let D := fun s => T X f s ∧ ((∃ d, Y d ∧ le d s) → MinAt Y s)
  have raise : ∀ z s, D z → le z s → (∃ d, Y d ∧ le d z) → MinAt Y s := by
    intro z s hz k ex
    obtain ⟨b,hb,l,r⟩ := hz.2 ex
    refine ⟨b,hb,trans l k,?_⟩
    intro c hc _
    exact (linearT X f h (y c hc) hz.1).elim (r c hc) (trans l)
  have dc : Closed X f D := by
    constructor
    · intro z hz
      refine ⟨stepT X f z hz.1,?_⟩
      rintro ⟨d,hd,ld⟩
      have k := (h z (inside X f h hz.1)).2
      em_cases u : ∃ b, Y b ∧ le b z
      · exact raise z _ hz k u
      · have q : ∀ b, Y b → le (f z) b :=
          fun b hb => (splitTower X f h (pivots X f h hz.1) (y b hb)).elim
            (fun w => False.elim (u ⟨b,hb,w⟩)) id
        exact ⟨d,hd,ld,fun b hb _ => trans ld (q b hb)⟩
    · intro Z s H l
      refine ⟨limitT X f Z s (fun z hz => (H z hz).1) l,?_⟩
      rintro ⟨d,hd,ld⟩
      em_cases u : ∃ z, Z z ∧ ∃ b, Y b ∧ le b z
      · obtain ⟨z,hz,v⟩ := u
        exact raise z s (H z hz) (l.2.1 z hz) v
      · refine ⟨d,hd,ld,?_⟩
        intro b hb _
        apply trans ld
        apply l.2.2 b (inside X f h (y _ hb))
        intro z hz
        exact (linearT X f h (H z hz).1 (y b hb)).elim id
          (fun v => False.elim (u ⟨z,hz,b,hb,v⟩))
  obtain ⟨b,hb,l,r⟩ := (ha D dc).2 ⟨a,ya,refl a⟩
  exact ⟨b,hb,fun c hc => (linearT X f h (y c hc) ha).elim (r _ hc) (trans l)⟩

theorem woM (h : Steps X f) (Y : (σ → Prop) → Prop) (y : ∀ z, Y z → M X f z)
    (a : σ → Prop) (ya : Y a) : ∃ b, Y b ∧ ∀ c, Y c → le b c :=
  woT X f h Y (fun z hz => box_elim (y z hz)) a (box_elim (y a ya)) ya

#classicism_check refl trans anti inside stepT limitT splitTower pivots linearT linearM stepM limitM upper fixed valid moves levels_linear total_ok lub_of_collect getChoice filled tcOfChosen rc_with_collection woT woM
#classicism_types refl trans anti inside stepT limitT splitTower pivots linearT linearM stepM limitM upper fixed valid moves levels_linear total_ok lub_of_collect getChoice filled tcOfChosen rc_with_collection woT woM

end Classicism.PersistentChain
