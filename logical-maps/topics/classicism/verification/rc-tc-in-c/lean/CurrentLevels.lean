import FragmentLabels
namespace Classicism.CurrentLevels
open MaskTest
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (r : α → D α)
def inductionR := ∀ P : D α, (∀ x, (∀ a, r a x → P a) → P x) → ∀ x, P x
def simulation (S : α → D α) :=
    ∀ x y, S x y → ∀ a, r a x → ∃ b, r b y ∧ S a b
def le (x y : α) := ∃ S, simulation r S ∧ S x y
def lt (x y : α) := ∃ b, r b y ∧ le r x b
theorem refl (x : α) : le r x x := by
  refine ⟨fun u v => u = v,?_,rfl⟩
  rintro a b e i d
  exact ⟨i,e ▸ d,rfl⟩
theorem step : simulation r (le r) := by
  rintro x y ⟨S,h,k⟩ a w
  obtain ⟨b,v,d⟩ := h x y k a w
  exact ⟨b,v,S,h,d⟩
theorem build (x y : α) (h : ∀ a, r a x → lt r a y) : le r x y := by
  refine ⟨fun i j => (i = x ∧ j = y) ∨ le r i j,?_,Or.inl ⟨rfl,rfl⟩⟩
  rintro i j (⟨l,m⟩ | w) a k
  · subst i
    subst j
    obtain ⟨b,c,d⟩ := h a k
    exact ⟨b,c,Or.inr d⟩
  · obtain ⟨b,c,d⟩ := step r _ _ w a k
    exact ⟨b,c,Or.inr d⟩
theorem trans (x y z : α) (h : le r x y) (k : le r y z) : le r x z := by
  refine ⟨fun i j => ∃ a, le r i a ∧ le r a j,?_,y,h,k⟩
  rintro i j ⟨a,u,v⟩ b c
  obtain ⟨d,e,f⟩ := step r _ _ u b c
  obtain ⟨w,p,q⟩ := step r _ _ v d e
  exact ⟨w,p,d,f,q⟩
theorem edge (x y : α) (v : r x y) : lt r x y := ⟨x,v,refl r _⟩
theorem raiseRight (x y z : α) (h : lt r x y) (k : le r y z) : lt r x z := by
  obtain ⟨a,m,n⟩ := h
  obtain ⟨b,c,d⟩ := step r _ _ k a m
  exact ⟨b,c,trans r _ _ _ n d⟩
theorem lowerLeft (x y z : α) (h : le r x y) (k : lt r y z) : lt r x z := by
  obtain ⟨a,m,n⟩ := k
  exact ⟨a,m,trans r _ _ _ h n⟩
theorem asym (d : inductionR r) : ∀ x, ¬lt r x x := by
  apply d (fun x => ¬lt r x x)
  rintro x ih ⟨a,k,v⟩
  exact ih a k (raiseRight r a x a (edge r a x k) v)
theorem excludes (d : inductionR r) (x y : α) (l : le r x y) (b : lt r y x) : False :=
  asym r d _ (lowerLeft r _ _ _ l b)
theorem weak (d : inductionR r) : ∀ y x, lt r x y → le r x y := by
  apply d (fun y => ∀ x, lt r x y → le r x y)
  rintro y ih x ⟨b,f,u⟩
  apply build
  intro a h
  exact ⟨b,f,ih b f a (step r x b u a h)⟩

theorem total (d : inductionR r) : ∀ x y, le r y x ∨ lt r x y := by
  apply d (fun x => ∀ y, le r y x ∨ lt r x y)
  intro x ih y
  em_cases z : lt r x y
  · exact Or.inr z
  · apply Or.inl
    apply build
    intro b k
    em_cases t : lt r b x
    · exact t
    · have n : le r x b := by
        apply build
        intro a h
        exact (ih a h b).elim (fun j => False.elim (t ⟨a,h,j⟩)) id
      exact False.elim (z ⟨b,k,n⟩)
theorem minimum (d : inductionR r) (P : D α) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → le r x y := by
  let good := ∃ x, P x ∧ ∀ y, P y → le r x y
  have l : ∀ z, ∀ x, le r x z → P x → good := by
    apply d (fun z => ∀ x, le r x z → P x → good)
    intro z ih x a b
    em_cases v : ∃ y, P y ∧ lt r y x
    · obtain ⟨y,t,k⟩ := v
      obtain ⟨w,m,n⟩ := raiseRight r _ _ _ k a
      exact ih w m y n t
    · exact ⟨x,b,fun y t => (total r d y x).elim id (fun q => False.elim (v ⟨y,t,q⟩))⟩
  obtain ⟨x,t⟩ := h
  exact l x x (refl r x) t
theorem paired (d : inductionR r) (C : α → α → D α)
    (v : ∀ x y z, C x y z → ∀ a b, r a x → r b y → ∃ c, r c z ∧ C a b c) :
    ∀ z x y, C x y z → le r x z ∨ le r y z := by
  apply d (fun z => ∀ x y, C x y z → le r x z ∨ le r y z)
  intro z ih x y h
  rcases total r d z x with i|⟨a,p,m⟩
  · exact Or.inl i
  rcases total r d z y with j|⟨b,q,n⟩
  · exact Or.inr j
  obtain ⟨c,k,u⟩ := v x y z h a b p q
  rcases ih c k a b u with l|l
  · exact False.elim (asym r d _ ⟨c,k,trans r _ _ _ m l⟩)
  · exact False.elim (asym r d _ ⟨c,k,trans r _ _ _ n l⟩)

#classicism_check refl step build trans edge raiseRight lowerLeft asym excludes weak total minimum paired
#classicism_types refl step build trans edge raiseRight lowerLeft asym excludes weak total minimum paired
end Classicism.CurrentLevels
