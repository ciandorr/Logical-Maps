import Heights
namespace Classicism.FinHist
open Heights
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]

def nilH : ι → Prop := fun _ => False
def addH (H : ι → Prop) (x y : ι) := H y ∨ y = x
def closed (P : (ι → Prop) → Prop) :=
  □ (P nilH) ∧ □ (∀ H x, P H → P (addH H x))
def small (H : ι → Prop) := □ (∀ P, closed P → P H)

theorem recH {H : ι → Prop} (t : small H) (P : (ι → Prop) → Prop) (p : closed P) :
    P H := box_elim t P p

theorem smallZero : small (nilH : ι → Prop) :=
  nec% (show ∀ P : (ι → Prop) → Prop, closed P → P nilH from fun _ h => box_elim h.1)

theorem smallAdd (H : ι → Prop) (x : ι) (t : small H) : small (addH H x) :=
  modal_K _ _ (nec% (show (∀ P, closed P → P H) → ∀ P, closed P → P (addH H x)
    from fun k P u => box_elim u.2 H x (k P u))) t

theorem smallClosed : closed (@small ι) := ⟨nec% (smallZero (ι := ι)),nec% (smallAdd (ι := ι))⟩

def imm (H : ι → Prop) := ∀ x, H x → □ (H x)
def liftAll (H : ι → Prop) := ∀ P : ι → Prop, (∀ x, H x → □ (P x)) → □ (∀ x, H x → P x)

theorem immZero : imm (nilH : ι → Prop) := fun _ t => False.elim t
theorem immAdd (H : ι → Prop) (x : ι) (h : imm H) : imm (addH H x) := by
  rintro y (u|u)
  · exact modal_K _ _ (nec% (show H y → addH H x y from Or.inl)) (h y u)
  · exact modal_K _ _ (nec% (show y = x → addH H x y from Or.inr)) (necessity_of_identity y x u)
theorem immOf {H : ι → Prop} (t : small H) : imm H :=
  recH t imm ⟨nec% (immZero (ι := ι)),nec% (immAdd (ι := ι))⟩

theorem liftZero : liftAll (nilH : ι → Prop) :=
  fun P _ => nec% (show ∀ x, nilH x → P x from fun _ k => False.elim k)
theorem liftAdd (H : ι → Prop) (x : ι) (h : liftAll H) : liftAll (addH H x) := by
  intro P t
  have a := h P (fun y j => t y (Or.inl j))
  have b := t x (Or.inr rfl)
  exact modal_K _ _ (modal_K _ _ (nec% (show (∀ y, H y → P y) → P x →
    ∀ y, addH H x y → P y from
    fun u v y w => Or.elim w (u y) (fun e => e.symm ▸ v))) a) b
theorem liftOf {H : ι → Prop} (t : small H) : liftAll H :=
  recH t liftAll ⟨nec% (liftZero (ι := ι)),nec% (liftAdd (ι := ι))⟩

theorem dup {H : ι → Prop} (t : small H) (x : ι) (h : H x) : addH H x = H := by
  apply intensionality
  exact modal_K _ _ (nec% (show H x → ∀ y, addH H x y ↔ H y from
    fun k y => ⟨fun j => Or.elim j id (fun e => e.symm ▸ k),Or.inl⟩)) (immOf t x h)

def rigidKeys (g : Prop) (H : ι → Prop) :=
  ∀ x y, H x → H y → x ≠ y → later g (x ≠ y)
theorem rigidOld {g : Prop} (H : ι → Prop) (x : ι) (r : rigidKeys g (addH H x)) :
    rigidKeys g H := fun y z a b => r y z (Or.inl a) (Or.inl b)
theorem fresh {g : Prop} {H : ι → Prop} (t : small H) (x : ι) (f : ¬ H x)
    (r : rigidKeys g (addH H x)) : later g (∀ y, H y → y ≠ x) := by
  have k := liftOf t (fun y => g → y ≠ x) (fun y v =>
    r y x (Or.inl v) (Or.inr rfl) (fun e => f (e ▸ v)))
  exact modal_K _ _ (nec% (show (∀ y, H y → g → y ≠ x) →
    g → ∀ y, H y → y ≠ x from fun u c y h => u y h c)) k

def joinH (A B : ι → Prop) (x : ι) := A x ∨ B x
theorem joinZero (A : ι → Prop) : joinH A nilH = A := by
  apply intensionality
  exact nec% (show ∀ x, joinH A nilH x ↔ A x from fun _ =>
    ⟨fun h => Or.elim h id False.elim,Or.inl⟩)
theorem joinAdd (A B : ι → Prop) (x : ι) :
    joinH A (addH B x) = addH (joinH A B) x := by
  apply intensionality
  exact nec% (show ∀ y, joinH A (addH B x) y ↔ addH (joinH A B) x y from
    fun _ => ⟨fun h => Or.elim h (fun u => Or.inl (Or.inl u))
      (fun t => Or.elim t (fun u => Or.inl (Or.inr u)) Or.inr),
      fun h => Or.elim h (fun t => Or.elim t Or.inl (fun u => Or.inr (Or.inl u)))
        (fun u => Or.inr (Or.inr u))⟩)
theorem joinStep (A B : ι → Prop) (x : ι) (t : small (joinH A B)) :
    small (joinH A (addH B x)) := by
  rw [joinAdd]
  exact smallAdd _ _ t
theorem joinSmall {A B : ι → Prop} (h : small A) (k : small B) : small (joinH A B) := by
  apply recH k (fun Y => small (joinH A Y))
  exact ⟨modal_K _ _ (nec% (show small A → small (joinH A nilH) from
    fun t => (joinZero A).symm ▸ t)) (modal_four _ h),nec% (joinStep A)⟩

abbrev Pred (ι : Type) := ι → Prop
abbrev Pair (ι τ : Type) := ι → τ → Prop
def kv (x : ι) (y : τ) : Pair ι τ := fun a b => x = a ∧ y = b
theorem coords (x : ι) (y : τ) (a : ι) (b : τ) (h : kv x y = kv a b) : x = a ∧ y = b := by
  have t : kv a b a b := ⟨rfl,rfl⟩
  rw [← h] at t
  exact t
def cross (A : Pred ι) (B : Pred τ) : Pred (Pair ι τ) :=
  fun z => ∃ x y, A x ∧ B y ∧ z = kv x y
def colH (A : Pred ι) (b : τ) : Pred (Pair ι τ) := fun z => ∃ x, A x ∧ z = kv x b

theorem colZero (b : τ) : colH (nilH : Pred ι) b = nilH := by
  apply intensionality
  exact nec% (show ∀ z, colH (nilH : Pred ι) b z ↔ nilH z from fun _ =>
    ⟨fun h => h.elim fun _ t => t.1,False.elim⟩)
theorem colAdd (A : Pred ι) (a : ι) (b : τ) :
    colH (addH A a) b = addH (colH A b) (kv a b) := by
  apply intensionality
  exact nec% (show ∀ z, colH (addH A a) b z ↔ addH (colH A b) (kv a b) z from by
    intro z
    constructor
    · rintro ⟨x,(t|e),u⟩
      · exact Or.inl ⟨x,t,u⟩
      · rw [e] at u
        exact Or.inr u
    · rintro (⟨x,t,u⟩|e)
      · exact ⟨x,Or.inl t,u⟩
      · exact ⟨a,Or.inr rfl,e⟩)
theorem colStep (b : τ) (A : Pred ι) (a : ι) (h : small (colH A b)) :
    small (colH (addH A a) b) := by
  rw [colAdd]
  exact smallAdd _ _ h
theorem colEmpty (b : τ) : small (colH (nilH : Pred ι) b) := by
  rw [colZero]
  exact smallZero
theorem colSmall (b : τ) {A : Pred ι} (h : small A) : small (colH A b) :=
  recH h (fun T => small (colH T b)) ⟨nec% (colEmpty b),nec% (colStep b)⟩
theorem crossZero (A : Pred ι) : cross A (nilH : Pred τ) = nilH := by
  apply intensionality
  exact nec% (show ∀ z, cross A (nilH : Pred τ) z ↔ nilH z from fun _ =>
    ⟨fun h => h.elim fun _ t => t.elim fun _ u => u.2.1,False.elim⟩)
theorem crossAdd (A : Pred ι) (B : Pred τ) (b : τ) :
    cross A (addH B b) = joinH (cross A B) (colH A b) := by
  apply intensionality
  exact nec% (show ∀ z, cross A (addH B b) z ↔ joinH (cross A B) (colH A b) z from by
    intro z
    constructor
    · rintro ⟨x,y,t,(s|e),u⟩
      · exact Or.inl ⟨x,y,t,s,u⟩
      · rw [e] at u
        exact Or.inr ⟨x,t,u⟩
    · rintro (⟨x,y,t,s,u⟩|⟨x,t,u⟩)
      · exact ⟨x,y,t,Or.inl s,u⟩
      · exact ⟨x,b,t,Or.inr rfl,u⟩)
theorem crossStart (A : Pred ι) : small (cross A (nilH : Pred τ)) := by
  rw [crossZero]
  exact smallZero
theorem crossStep (A : Pred ι) (h : small A) (B : Pred τ) (b : τ)
    (k : small (cross A B)) : small (cross A (addH B b)) := by
  rw [crossAdd]
  exact joinSmall k (colSmall b h)
theorem crossSmall {A : Pred ι} {B : Pred τ} (h : small A) (k : small B) : small (cross A B) :=
  recH k (fun Y => small (cross A Y))
    ⟨nec% (crossStart A),modal_K _ _ (nec% (crossStep A)) (modal_four _ h)⟩

#classicism_check recH smallZero smallAdd smallClosed immZero immAdd immOf liftZero liftAdd liftOf dup rigidOld fresh joinZero joinAdd joinStep joinSmall coords colZero colAdd colStep colEmpty colSmall crossZero crossAdd crossStart crossStep crossSmall
#classicism_types recH smallZero smallAdd smallClosed immZero immAdd immOf liftZero liftAdd liftOf dup rigidOld fresh joinZero joinAdd joinStep joinSmall coords colZero colAdd colStep colEmpty colSmall crossZero crossAdd crossStart crossStep crossSmall
end Classicism.FinHist
