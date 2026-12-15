import NarrowChain
namespace Classicism.DenseSpine
open FutureRec Heights Forest CurrentHeight MaskTest DenseCut RegularNames Uniform
open CurrentLevels ForcedRange
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
open CutSwitch
variable (g c : Prop) (x a b : N σ)
def part (a : N σ) := member g a ∧ forced g c a x ∧ sound g c a
def code (a : N σ) : D (N σ) := fun y => c ∧ a = y
theorem codeEq (h : later c (a = b)) : code c a = code c b := by
  apply intensionality
  have m : (c → a = b) → ∀ w, code c a w ↔ code c b w :=
    fun t _ => ⟨fun v => ⟨v.1,(t v.1).symm.trans v.2⟩,fun v => ⟨v.1,(t v.1).trans v.2⟩⟩
  exact modal_K _ _ (nec% m) h
theorem fromCode (h : code c a = code c b) : later c (a = b) := by
  have m : code c a = code c b → c → a = b := by
    intro w u
    have v : code c b b := ⟨u,rfl⟩
    rw [← w] at v
    exact v.2
  exact modal_K _ _ (nec% m) (necessity_of_identity _ _ h)
theorem inheritPart (s : later c g) (h : part g c x a) (t : prior g b a) :
    part g c x b := by
  have v : forced g c b x := mpG (mpG (carry (nec% ((forestLaws g).1 b a x)))
    (guardEdge g c s _ _ t)) h.2.1
  exact ⟨(priorMember g _ _ t).1,v,inherits g c a b s h.2.2 t⟩
theorem notPoss (m : ◇ c) (p : Prop) (h : later c p) : poss c p := by
  intro t
  exact not_dia_of_box_not _ (modal_K _ _ (modal_K _ _ (nec% (show (c → p) → (c → ¬p) →
    ¬ c from fun i j u => j u (i u))) h) t) m
theorem orderedAt (w : forced g c a x) (t : forced g c b x)
    (n : ¬poss c (a = b)) (k : ¬poss c (prior g b a)) : forced g c a b := by
  have m : prior g a x → prior g b x → a ≠ b → ¬prior g b a → prior g a b :=
    fun i j e v => ((cutBranch g x).2.2 a b i j e).elim id (fun h => False.elim (v h))
  exact mpG (mpG (mpG (mpG (carry (nec% m)) w) t) (byPoss n)) (byPoss k)
theorem before (s : later c g) (w : part g c x a) (t : part g c x b)
    (h : lt (prior g) a b) : forced g c a b := by
  apply orderedAt g c x a b w.2.1 t.2.1
  · intro n
    have e := liftPoss (carry (nec% (show a = b → b = a from Eq.symm))) n
    exact excludes _ (ordinary g) b a (upper g c a b s w.2.2 e) h
  · intro n
    have l := lower g c a b s w.2.2 n
    exact excludes _ (ordinary g) b a (weak _ (ordinary g) _ _ l) h
theorem same (s : later c g) (w : part g c x a) (t : part g c x b)
    (h : le (prior g) a b) (k : le (prior g) b a) : later c (a = b) := by
  have l : later c (¬prior g a b) :=
    byPoss (fun j => excludes _ (ordinary g) b a k (lower g c b a s t.2.2 j))
  have m : later c (¬prior g b a) :=
    byPoss (fun j => excludes _ (ordinary g) a b h (lower g c a b s w.2.2 j))
  have d : prior g a x → prior g b x → ¬prior g a b → ¬prior g b a → a = b := by
    intro i j u v
    rcases (forestLaws g).2.1 a b x i j with e|e|e
    · exact e
    · exact False.elim (u e)
    · exact False.elim (v e)
  exact mpG (mpG (mpG (mpG (carry (nec% d)) w.2.1) t.2.1) l) m
theorem toHeight (s : later c g) (m : ◇ c) (t : part g c x b)
    (h : forced g c a b) : lt (prior g) a b := lower g c b a s t.2.2 (notPoss c m _ h)
theorem strong (s : later c g) (w : part g c x a) (t : forced g c b x)
    (k : ill g c b) : forced g c a b := by
  apply orderedAt g c x a b w.2.1 t
  · intro n
    exact k (accessibleNow g c a b s w.2.2
      (liftPoss (carry (nec% (show a = b → b = a from Eq.symm))) n))
  · intro n
    obtain ⟨y,h,v⟩ := hits g c a b w.2.2 n
    exact k (accessibleNow g c y b s (inherits g c _ _ s w.2.2 h) v)

def image (M : D (N σ)) := ∃ a, part g c x a ∧ code c a = M
def less (M L : D (N σ)) := later c (∀ i j, M i → L j → prior g i j)
theorem compare : less g c (code c a) (code c b) ↔ forced g c a b := by
  have h : c → (∀ i j, code c a i → code c b j → prior g i j) → prior g a b :=
    fun t v => v a b ⟨t,rfl⟩ ⟨t,rfl⟩
  have k : prior g a b → ∀ i j, code c a i → code c b j → prior g i j := by
    rintro l _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact l
  exact ⟨fun t => mpG (mpG (carry (nec% h)) (trueThere c)) t,
    fun t => mpG (carry (nec% k)) t⟩
theorem slice (s : later c g) (m : ◇ c) (w : part g c x a) (M : D (N σ))
    (h : image g c x M) (k : less g c M (code c a)) :
    ∃ y, prior g y a ∧ code c y = M := by
  obtain ⟨b,t,rfl⟩ := h
  have n := toHeight g c x b a s m w ((compare g c b a).mp k)
  obtain ⟨y,d,l⟩ := ForceSwitch.pick g b a n
  exact ⟨y,d,codeEq c y b (same g c x y b s (inheritPart g c x a y s w d) t l.2.2 l.2.1)⟩
def restrict (M L : D (N σ)) := image g c x M ∧ less g c M L
theorem induct (s : later c g) (m : ◇ c) :
    internalWF (restrict g c x) (image g c x) := by
  intro P h
  have j : ∀ a, part g c x a → P (code c a) := by
    apply ordinary g (fun a => part g c x a → P (code c a))
    intro a ih w
    apply h _ ⟨a,w,rfl⟩
    intro M k
    obtain ⟨y,l,rfl⟩ := slice g c x a s m w M k.1 k.2
    exact ih y l (inheritPart g c x a y s w l)
  rintro _ ⟨a,w,rfl⟩
  exact j a w

theorem here (w : part g c x a) : image g c x (code c a) := ⟨a,w,rfl⟩
theorem laws (m : ◇ c) : Blocks.OrderLaws (restrict g c x) (image g c x) := by
  constructor
  · rintro _ ⟨a,_,rfl⟩ k
    exact noEdge g c a m ((compare g c a a).mp k.2)
  · rintro _ _ _ ⟨a,_,rfl⟩ ⟨b,_,rfl⟩ ⟨d,_,rfl⟩ i j
    exact ⟨i.1,(compare g c a d).mpr (mpG (mpG (carry (nec% ((forestLaws g).1 a b d)))
      ((compare g c a b).mp i.2)) ((compare g c b d).mp j.2))⟩
theorem chain (s : later c g) : Chain (restrict g c x) (image g c x) := by
  rintro _ _ ⟨a,w,rfl⟩ ⟨b,t,rfl⟩ k
  rcases total _ (ordinary g) a b with j|j
  · rcases total _ (ordinary g) b a with h|h
    · exact False.elim (k (codeEq c a b (same g c x a b s w t h j)))
    · exact Or.inr ⟨here g c x b t,(compare g c b a).mpr (before g c x b a s t w h)⟩
  · exact Or.inl ⟨here g c x a w,(compare g c a b).mpr (before g c x a b s w t j)⟩
theorem wellOrder (s : later c g) (m : ◇ c) :
    LexOrder.wo (image g c x) (restrict g c x) :=
  ⟨laws g c x m,chain g c x s,induct g c x s m⟩
theorem initial (s : later c g) (m : ◇ c) (w : part g c x a) :
    ∀ M, restrict g c x M (code c a) ↔ ∃ y, prior g y a ∧ code c y = M := by
  intro M
  refine ⟨fun k => slice g c x a s m w M k.1 k.2,?_⟩
  rintro ⟨y,h,rfl⟩
  exact ⟨here g c x _ (inheritPart g c x a y s w h),
    (compare g c y a).mpr (guardEdge g c s _ _ h)⟩
theorem mapsLess (s : later c g) (w : part g c x a) (t : prior g a b) :
    restrict g c x (code c a) (code c b) :=
  ⟨here g c x a w,(compare g c a b).mpr (guardEdge g c s _ _ t)⟩

#classicism_check codeEq fromCode inheritPart notPoss orderedAt before same toHeight strong compare slice induct here laws chain wellOrder initial mapsLess
#classicism_types codeEq fromCode inheritPart notPoss orderedAt before same toHeight strong compare slice induct here laws chain wellOrder initial mapsLess
end Classicism.DenseSpine
