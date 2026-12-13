import StringLift
namespace Classicism.FirstBit
open Heights Uniform FinHist CriticalCut PowerProxy SettledParts EntryGuards StringLift
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop) (A : Pred α) (R : α → Pred α)
def earlier := ∀ i, A i → ∀ j, A j → constant g (R i j)
def differs (X Y : Pred α) (i : α) := ¬(X i ↔ Y i)
def starts (X Y : Pred α) (i : α) :=
  differs X Y i ∧ ∀ j, A j → R j i → (X j ↔ Y j)
def least := ∀ P : Pred α, (∃ i, A i ∧ P i) →
  ∃ i, A i ∧ P i ∧ ∀ j, A j → R j i → ¬P j
variable (X Y : Pred α)
theorem opposite (p q : Prop) (l : constant g p) (h : constant g q) (j : ¬(p ↔ q)) :
    later g (¬(p ↔ q)) := by
  em_cases a : p
  · have b : ¬q := fun u => j ⟨fun _ => u,fun _ => a⟩
    exact mpG (mpG (carry (nec% (show p → ¬q → ¬(p ↔ q) from
        fun t e f => e (f.mp t)))) (l.1 a)) (h.2 b)
  · have b : q := by
      em_cases v : q
      · exact v
      · exact False.elim (j ⟨fun t => False.elim (a t),fun t => False.elim (v t)⟩)
    exact mpG (mpG (carry (nec% (show ¬p → q → ¬(p ↔ q) from
        fun t e f => t (f.mpr e)))) (l.2 a)) (h.1 b)
theorem distinction (x : part g A X) (y : part g A Y) (i : α) (t : A i) :
    constant g (X i ↔ Y i) :=
  ⟨one g _ _ (x.2 i t) (y.2 i t),opposite g _ _ (x.2 i t) (y.2 i t)⟩
theorem earlierSame (r : earlier g A R) (x : part g A X) (y : part g A Y)
    (i : α) (t : A i) (j : α) (c : A j)
    (e : R j i → (X j ↔ Y j)) : later g (R j i → (X j ↔ Y j)) := by
  em_cases a : R j i
  · exact mpG (carry (nec% (show (X j ↔ Y j) → R j i → (X j ↔ Y j) from fun v _ => v)))
      ((distinction g A X Y x y j c).1 (e a))
  · exact mpG (carry (nec% (show ¬R j i → R j i → (X j ↔ Y j) from
      fun v b => False.elim (v b)))) ((r j c i t).2 a)
theorem keep (r : earlier g A R) (w : wi g A) (x : part g A X) (y : part g A Y)
    (i : α) (t : A i) (h : starts A R X Y i) : later g (starts A R X Y i) :=
  both ((distinction g A X Y x y i t).2 h.1)
    (w (fun j => R j i → (X j ↔ Y j))
      (fun j u => earlierSame g A R X Y r x y i t j u (h.2 j u)))
theorem reflect (r : earlier g A R) (s : steady g A)
    (x : part g A X) (y : part g A Y)
    (i : α) (t : A i) (m : poss g (starts A R X Y i)) : starts A R X Y i := by
  constructor
  · intro e
    exact m (mpG (carry (nec% (show (X i ↔ Y i) → ¬starts A R X Y i from
      fun b h => h.1 b))) ((distinction g A X Y x y i t).1 e))
  · intro j u l
    em_cases a : X j ↔ Y j
    · exact a
    · have f : A j → R j i → ¬(X j ↔ Y j) → ¬starts A R X Y i :=
        fun b q n h => n (h.2 j b q)
      exact False.elim (m (mpG (mpG (mpG (carry (nec% f)) (s j u)) ((r j u i t).1 l))
        ((distinction g A X Y x y j u).2 a)))
theorem existsLater (k : least A R) (i : α) (h : A i) (b : differs X Y i) :
    ∃ j, A j ∧ starts A R X Y j := by
  obtain ⟨j,c,d,l⟩ := k (differs X Y) ⟨i,h,b⟩
  refine ⟨j,c,d,?_⟩
  intro u t a
  em_cases m : X u ↔ Y u
  · exact m
  · exact False.elim (l u t a m)
theorem first (r : earlier g A R) (s : steady g A) (w : wi g A)
    (k : poss g (least A R)) (x : part g A X) (y : part g A Y) (n : X ≠ Y) :
    ∃ i, A i ∧ starts A R X Y i := by
  em_cases b : ∃ i, A i ∧ differs X Y i
  · obtain ⟨i,h,c⟩ := b
    have u : later g (least A R → ∃ j, A j ∧ starts A R X Y j) :=
      mpG (mpG (carry (nec% (show A i → differs X Y i → least A R →
        ∃ j, A j ∧ starts A R X Y j from fun e f a => existsLater A R X Y a i e f)))
        (s i h)) ((distinction g A X Y x y i h).2 c)
    obtain ⟨j,t,m⟩ := occurs g A (starts A R X Y) w (liftPoss u k)
    exact ⟨j,t,reflect g A R X Y r s x y j t m⟩
  · apply False.elim
    apply n
    apply SettledParts.ext g A w X Y x y
    intro i h
    em_cases a : X i ↔ Y i
    · exact a
    · exact False.elim (b ⟨i,h,a⟩)

variable (B : Pred α)
def segment := ∀ i j, A i → A j → B j → ¬B i → R j i
theorem readBit (e : segment A R B) (x : part g A X) (y : part g A Y)
    (i : α) (t : A i) (h : starts A R X Y i) : agrees B X Y ↔ ¬B i := by
  refine ⟨fun u b => h.1 (u i b),?_⟩
  intro n j b
  em_cases a : A j
  · exact h.2 j a (e i j t a b n)
  · exact ⟨fun u => False.elim (a (box_elim x.1 j u).2),
      fun u => False.elim (a (box_elim y.1 j u).2)⟩
theorem exactFuture (r : earlier g A R) (s : steady g A) (w : wi g A)
    (e : later g (segment A R B)) (x : part g A X) (y : part g A Y)
    (i : α) (t : A i) (h : starts A R X Y i) : later g (agrees B X Y ↔ ¬B i) :=
  mpG (mpG (mpG (mpG (mpG (carry (nec% (show segment A R B → part g A X → part g A Y → A i → starts A R X Y i → (agrees B X Y ↔ ¬B i) from fun a b c => readBit g A R X Y B a b c i))) e)
    (persist g A X w x)) (persist g A Y w y)) (s i t)) (keep g A R X Y r w x y i t h)

#classicism_check opposite distinction earlierSame keep reflect existsLater first readBit exactFuture
#classicism_types opposite distinction earlierSame keep reflect existsLater first readBit exactFuture
end Classicism.FirstBit
