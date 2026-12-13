import SwitchGuard
namespace Classicism.SplitPairs
open FinClique FinPower FinHist SwitchGuard Switches
set_option linter.unusedSectionVars false
variable {σ τ : Type} [Ty σ] [Ty τ]

theorem flip (X Y : Item σ) (u : coex X Y) : coex Y X := fun a => (u a).symm
theorem link (X Y Z : Item σ) (u : coex X Y) (v : coex Y Z) : coex X Z :=
  fun a => (u a).trans (v a)
theorem diff (X Y A B : Item σ) (u : coex A X) (v : coex B Y) (d : near X Y) :
    near A B := fun t => d (link _ _ _ (flip _ _ u) (link _ _ _ t v))

def missed (P : Pred (Item σ)) :=
  ∃ F, small F ∧ ∀ x, P x → ∃ y, F y ∧ coex x y
theorem refill (P : Pred (Item σ)) (a : ¬missed P) : replenish near P := by
  intro F h
  em_cases t : ∃ x, P x ∧ ∀ y, F y → near x y ∧ near y x
  · exact t
  · apply False.elim
    apply a
    refine ⟨F,h,?_⟩
    intro x d
    em_cases k : ∃ y, F y ∧ coex x y
    · exact k
    · exact False.elim (t ⟨x,d,fun y w => ⟨fun e => k ⟨y,w,e⟩,
        fun e => k ⟨y,w,flip _ _ e⟩⟩⟩)
theorem infOf (P : Pred (Item σ)) (a : replenish near P) : infinite (Item σ) := by
  intro F h
  obtain ⟨x,_,k⟩ := a F h
  exact ⟨x,fun w => (k x w).1 (fun _ => Iff.rfl)⟩

variable (p : Prop) (L : τ → Pred (Item σ)) (C : Pred τ)
def success (x : Item σ) :=
  ∃ c y z, C c ∧ coex y x ∧ coex z x ∧ L c y ∧ L c z ∧ goal p L c y z
def bad (x : Item σ) := ¬success p L C x
theorem carry (x y : Item σ) (e : coex y x) (d : bad p L C x) : bad p L C y := by
  rintro ⟨c,u,v,k,a,b,z⟩
  exact d ⟨c,u,v,k,link _ _ _ a e,link _ _ _ b e,z⟩
theorem works (h : p) : Palette.compatible near L (goal p L) :=
  fun _ _ _ t u v => dia_intro _ ⟨h,t,u,v⟩

theorem clearAll (n : ¬vicinity) (r : replenish near (bad p L C)) :
    Palette.clear near (bad p L C) C L (goal p L) := by
  intro S s k I h
  obtain ⟨F,fx,fb,fd⟩ := many _ _ r I h
  let D := cross I (power S)
  have d : small D := crossSmall h (powerFin s.1)
  obtain ⟨G,o,_,b⟩ := reindex _ _ (infOf _ r) k D d
  obtain ⟨T,t,v⟩ := clip G d o
  obtain ⟨A,a,w⟩ := moving p L S n s.1 t
  have dom : ∀ i, I i → ∀ Z, power S Z → D (kv i Z) :=
    fun i e Z z => ⟨i,Z,e,z,rfl⟩
  let cand := fun i Z y => G (kv i Z) y ∧ T y
  let out := fun i z => ∃ x U y, F i x ∧ power S U ∧ cand i U y ∧
      z = A x y ∧ ∀ c, S c → ¬ L c z
  refine ⟨out,?_,?_,?_⟩
  · intro i e
    obtain ⟨x,j⟩ := fx i e
    let P := fun U c => ∃ y, cand i U y ∧ L c (A x y)
    have u : ∀ U V c, power S U → power S V → S c → P U c → P V c → U = V := by
      rintro U V c z l m ⟨y,g,q⟩ ⟨y',g',q'⟩
      em_cases h' : U = V
      · exact h'
      · have both := b _ _ (dom i e U z) (dom i e V l)
          (fun eq => h' (coords _ _ _ _ eq).2) y y' g.1 g'.1
        exact False.elim (fb i e x j ⟨c,_,_,box_elim s.2 c m,a x y,a x y',q,q',
          w x y x y' g.2 g'.2 both.2 c m⟩)
    obtain ⟨U,z,l⟩ := Palette.diagonal _ s.1 P u
    obtain ⟨y,g⟩ := v _ (dom i e U z)
    exact ⟨A x y,x,U,y,j,z,g,rfl,fun c m q => l c m ⟨y,g,q⟩⟩
  · rintro i e _ ⟨x,U,y,j,_,_,rfl,m⟩
    exact ⟨carry p L C _ _ (a x y) (fb i e x j),m⟩
  · rintro i j e f u _ _ ⟨x,U,y,g,z,l,rfl,_⟩ ⟨x',V,y',g',z',l',rfl,_⟩
    have both := b _ _ (dom i e U z) (dom j f V z')
      (fun eq => u (coords _ _ _ _ eq).1) y y' l.1 l'.1
    exact ⟨diff _ _ _ _ (a x y) (a x' y') (fd i j e f u x x' g g'),
      w x y x' y' l.2 l'.2 both.2⟩
theorem splitPairs (n : ¬vicinity) (v : p) (f : small C) (u : ∀ x, ∃ c, C c ∧ L c x) :
    missed (bad p L C) := by
  em_cases t : missed (bad p L C)
  · exact t
  · have r := refill _ t
    exact False.elim (Palette.defeat _ _ _ _ _ f (infOf _ r) u
      (works p L v) (clearAll p L C n r) r)

#classicism_check flip link diff refill infOf carry works clearAll splitPairs
#classicism_types flip link diff refill infOf carry works clearAll splitPairs
end Classicism.SplitPairs
