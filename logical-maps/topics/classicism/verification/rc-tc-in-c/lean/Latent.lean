import PersistentOrder
namespace Classicism.Latent
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D σ) (q r : σ → D σ) (g : Prop)
def limits (D' : D ι) :=
  ∀ F : ι → D σ, (∀ h, D' h → ∀ x y, F h x → F h y → x = y) →
  ∃ b, A b ∧ ∀ h x, D' h → A x → F h x → q x b
def bounds (M : ι → D σ) (h : ι) (b : σ) := A b ∧ ∀ x, A x → M h x → q x b
theorem uniform (D' : D ι) (M : ι → D σ) (t : transitive q)
    (u : limits A q D') (z : RC σ) :
    ∃ b, A b ∧ ∀ h, D' h → (∃ a, bounds A q M h a) → bounds A q M h b := by
  obtain ⟨K,s⟩ := hasSelector z
  let F := fun h x => bounds A q M h x ∧ K (bounds A q M h) x
  have k : ∀ h, D' h → ∀ x y, F h x → F h y → x = y := by
    intro h _ x y l m
    obtain ⟨_,_,_,c⟩ := s _ ⟨x,l.1⟩
    exact (c x l.2).trans (c y m.2).symm
  obtain ⟨b,i,l⟩ := u F k
  refine ⟨b,i,?_⟩
  intro h v a
  obtain ⟨x,w,d,_⟩ := s _ a
  exact ⟨i,fun y e f => t y x b (w.2 y e f) (l h x v w.1 ⟨w,d⟩)⟩
def fixedBy (H : D σ) (x : σ) := □ (∀ y, H y → x = y)
def maskAt (c : Prop) (x : σ) : D σ := fun y => c ∧ x = y
theorem covered (c : Prop) (x : σ) : fixedBy (maskAt c x) x :=
  nec% (show ∀ y, maskAt c x y → x = y from fun _ v => v.2)
theorem equalOn (c : Prop) (x y : σ) (h : fixedBy (maskAt c x) y) :
    later c (y = x) :=
  modal_K _ _ (nec% (show (∀ z, maskAt c x z → y = z) → c → y = x
    from fun a t => a x ⟨t,rfl⟩)) h
theorem masked (c : Prop) (x : σ) (f : ¬c) (l : later c g) :
    missed (allAt σ) g (maskAt c x) :=
  ⟨modal_K _ _ (nec% (show (c → g) → ∀ y, maskAt c x y → allAt σ y ∧ g
    from fun t _ v => ⟨trivial,t v.1⟩)) l,
    fun _ => ⟨fun v => f v.1,fun h => False.elim h⟩⟩
def tail (b x : σ) := A x ∧ ¬q x b
def projects (b : σ) :=
   ∀ x, tail A q b x → ∀ c : Prop, ¬c → later c g →
     ∀ a, A a → ∃ y, A y ∧ ¬q y a ∧ later c (y = x)
theorem fromLimits (t : transitive q) (z : RC σ)
    (u : limits A q (missed (allAt σ) g)) :
    ∃ b, A b ∧ projects A q g b := by
  obtain ⟨b,v,k⟩ := uniform A q _ fixedBy t u z
  refine ⟨b,v,?_⟩
  intro x h c f l a i
  em_cases d : ∃ y, A y ∧ ¬q y a ∧ later c (y = x)
  · exact d
  · apply False.elim
    apply h.2
    have w : bounds A q fixedBy (maskAt c x) a := by
      refine ⟨i,?_⟩
      intro y e p
      em_cases j : q y a
      · exact j
      · exact False.elim (d ⟨y,e,j,equalOn c x y p⟩)
    exact (k _ (masked g c x f l) ⟨a,w⟩).2 x h.1 (covered c x)

def positional :=
  (∀ x, A x → ¬q x x) ∧
  (∀ x, A x → ∃ a, A a ∧ q x a) ∧
  (∀ x y z, A x → A y → A z → q x y → ¬q z y → q x z) ∧
  (∀ x y, A x → A y → q x y → ∃ z, A z ∧ r z y ∧ ∀ b, q z b ↔ q x b)
def falls (b : σ) := ∀ x, tail A q b x → ∀ c : Prop, ¬c → later c g →
    ∃ z, tail A q b z ∧ later c (r z x) ∧ ∀ d, q z d ↔ q x d
theorem fall (b : σ) (w : projects A q g b) (s : positional A q r)
    (v : persistent g r) : falls A q r g b := by
  intro x h c f l
  obtain ⟨a,u,j⟩ := s.2.1 x h.1
  obtain ⟨y,i,k,e⟩ := w x h c f l a u
  obtain ⟨z,t,d,m⟩ := s.2.2.2 x y h.1 i (s.2.2.1 x a y h.1 u i j k)
  have r' := GateWords.link _ _ _ l (v z y d).2
  have w' : y = x → r z y → r z x := fun a k => a ▸ k
  exact ⟨z,⟨t,fun a => h.2 ((m b).mp a)⟩,mpG (mpG (carry (nec% w')) e) r',m⟩
def cell (x y : σ) := A y ∧ ∀ d, q y d ↔ q x d
def descends (x : σ) (c : Prop) :=
  ∀ y, cell A q x y → ∃ z, cell A q x z ∧ later c (r z y)
theorem allCells (b : σ) (w : falls A q r g b) (x : σ) (k : tail A q b x)
    (c : Prop) (f : ¬c) (l : later c g) : descends A q r x c := by
  intro y h
  obtain ⟨z,d,t,s⟩ := w y ⟨h.1,fun a => k.2 ((h.2 b).mp a)⟩ c f l
  exact ⟨z,⟨d.1,fun a => (s a).trans (h.2 a)⟩,t⟩
theorem everywhere (t : transitive q) (z : RC σ) (w : limits A q (missed (allAt σ) g))
    (s : positional A q r) (v : persistent g r) :
    ∃ b, A b ∧ ∀ x, tail A q b x → ∀ c : Prop, ¬c → later c g → descends A q r x c := by
  obtain ⟨b,i,m⟩ := fromLimits A q g t z w
  exact ⟨b,i,allCells A q r g b (fall A q r g b m s v)⟩
theorem notWF (x : σ) (u : A x) (c : Prop) (l : descends A q r x c) :
    ¬internalWF (fun z y => later c (r z y)) (cell A q x) := by
  intro w
  apply w (fun _ => False) _ x ⟨u,fun _ => Iff.rfl⟩
  intro y k ih
  obtain ⟨z,_,t⟩ := l y k
  exact ih z t

#classicism_check uniform covered equalOn masked fromLimits fall allCells everywhere notWF
#classicism_types uniform covered equalOn masked fromLimits fall allCells everywhere notWF
end Classicism.Latent
