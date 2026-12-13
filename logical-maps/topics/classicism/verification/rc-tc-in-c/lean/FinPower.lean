import FinHist
namespace Classicism.FinPower
open FinHist
set_option linter.unusedSectionVars false
variable {ι τ : Type} [Ty ι] [Ty τ]
def inside (H A : Pred ι) := ∀ x, A x → H x
def power (H : Pred ι) (A : Pred ι) := small A ∧ □ (inside H A)
def shared (A Y Z : Pred ι) := ∀ x, Z x ↔ A x ∧ Y x
def restrictable (Y A : Pred ι) := ∃ Z, small Z ∧ shared A Y Z

theorem upInside {H A : Pred ι} (h : small H) (a : small A) (i : inside H A) :
    □ (inside H A) :=
  liftOf a H (fun x t => immOf h x (i x t))
theorem toPower {H A : Pred ι} (h : small H) (a : small A) (i : inside H A) :
    power H A := ⟨a,upInside h a i⟩
theorem extH {H A : Pred ι} (h : small H) (a : small A) (e : ∀ x, H x ↔ A x) : H = A := by
  apply intensionality
  exact modal_K _ _ (modal_K _ _ (nec% (show inside H A → inside A H →
    ∀ x, H x ↔ A x from fun p q x => ⟨q x,p x⟩))
    (upInside h a (fun x => (e x).mpr))) (upInside a h (fun x => (e x).mp))

theorem restrictZero (Y : Pred ι) : restrictable Y nilH :=
  ⟨nilH,smallZero,fun _ => ⟨fun k => False.elim k,fun k => k.1⟩⟩
theorem restrictAdd (Y A : Pred ι) (a : ι) (h : restrictable Y A) : restrictable Y (addH A a) := by
  obtain ⟨Z,s,t⟩ := h
  em_cases k : Y a
  · refine ⟨addH Z a,smallAdd _ _ s,?_⟩
    intro x
    constructor
    · rintro (d|d)
      · have v := (t x).mp d
        exact ⟨Or.inl v.1,v.2⟩
      · exact ⟨Or.inr d,d.symm ▸ k⟩
    · rintro ⟨(u|u),v⟩
      · exact Or.inl ((t x).mpr ⟨u,v⟩)
      · exact Or.inr u
  · refine ⟨Z,s,?_⟩
    intro x
    constructor
    · intro d
      have v := (t x).mp d
      exact ⟨Or.inl v.1,v.2⟩
    · rintro ⟨(u|u),v⟩
      · exact (t x).mpr ⟨u,v⟩
      · exact False.elim (k (u ▸ v))
theorem restrictNow (Y : Pred ι) {A : Pred ι} (h : small A) : restrictable Y A :=
  recH h (restrictable Y) ⟨nec% (restrictZero Y),nec% (restrictAdd Y)⟩
theorem allParts (Y : Pred ι) {H : Pred ι} (h : small H) :
    ∃ Z, power H Z ∧ shared H Y Z := by
  obtain ⟨Z,t,r⟩ := restrictNow Y h
  exact ⟨Z,toPower h t (fun x v => ((r x).mp v).1),r⟩

def mapped (x : ι) (F : Pred (Pred ι)) : Pred (Pred ι) :=
  fun Y => ∃ A, F A ∧ Y = addH A x
theorem mapEmpty (x : ι) : mapped x nilH = nilH := by
  apply intensionality
  exact nec% (show ∀ Y, mapped x nilH Y ↔ nilH Y from fun _ =>
    ⟨fun k => k.elim fun _ t => t.1,False.elim⟩)
theorem mapInsert (x : ι) (F : Pred (Pred ι)) (B : Pred ι) :
    mapped x (addH F B) = addH (mapped x F) (addH B x) := by
  apply intensionality
  exact nec% (show ∀ Y, mapped x (addH F B) Y ↔ addH (mapped x F) (addH B x) Y from by
    intro Y
    constructor
    · rintro ⟨A,(t|t),u⟩
      · exact Or.inl ⟨A,t,u⟩
      · rw [t] at u
        exact Or.inr u
    · rintro (⟨A,t,u⟩|u)
      · exact ⟨A,Or.inl t,u⟩
      · exact ⟨B,Or.inr rfl,u⟩)
theorem mapZ (x : ι) : small (mapped x nilH) := by
  rw [mapEmpty]
  exact smallZero
theorem mapS (x : ι) (F : Pred (Pred ι)) (B : Pred ι) (h : small (mapped x F)) :
    small (mapped x (addH F B)) := by
  rw [mapInsert]
  exact smallAdd _ _ h
theorem mapFin (x : ι) {F : Pred (Pred ι)} (h : small F) : small (mapped x F) :=
  recH h (fun T => small (mapped x T)) ⟨nec% (mapZ x),nec% (mapS x)⟩

theorem powerEmpty (A : Pred ι) :
    power nilH A ↔ addH nilH nilH A := by
  constructor
  · intro k
    exact Or.inr (extH k.1 smallZero (fun x => ⟨box_elim k.2 x,False.elim⟩))
  · rintro (h|h)
    · exact False.elim h
    · rw [h]
      exact toPower smallZero smallZero (fun _ h => h)
theorem emptyId : power (nilH : Pred ι) = addH nilH nilH :=
  intensionality _ _ (nec% (powerEmpty (ι := ι)))

theorem powerInsert (H : Pred ι) (x : ι) (h : small H) (A : Pred ι) :
    power (addH H x) A ↔ joinH (power H) (mapped x (power H)) A := by
  constructor
  · intro p
    have b := box_elim p.2
    em_cases c : A x
    · obtain ⟨Z,z,t⟩ := allParts A h
      refine Or.inr ⟨Z,z,extH p.1 (smallAdd _ _ z.1) ?_⟩
      intro y
      constructor
      · intro u
        rcases b y u with k|k
        · exact Or.inl ((t y).mpr ⟨k,u⟩)
        · exact Or.inr k
      · rintro (k|k)
        · exact ((t y).mp k).2
        · exact k.symm ▸ c
    · apply Or.inl
      apply toPower h p.1
      intro y v
      exact Or.elim (b y v) id (fun u => False.elim (c (u ▸ v)))
  · rintro (p|⟨Z,z,t⟩)
    · exact toPower (smallAdd _ _ h) p.1 (fun y k => Or.inl (box_elim p.2 y k))
    · rw [t]
      apply toPower (smallAdd _ _ h) (smallAdd _ _ z.1)
      intro y k
      exact Or.elim k (fun u => Or.inl (box_elim z.2 y u)) Or.inr
theorem addId (H : Pred ι) (x : ι) (h : small H) :
    power (addH H x) = joinH (power H) (mapped x (power H)) :=
  intensionality _ _ (modal_K _ _ (nec% (powerInsert H x)) (modal_four _ h))
def stage (H : Pred ι) := small H ∧ small (power H)
theorem start : stage (nilH : Pred ι) := by
  refine ⟨smallZero,?_⟩
  rw [emptyId]
  exact smallAdd _ _ smallZero
theorem next (H : Pred ι) (x : ι) (t : stage H) : stage (addH H x) := by
  refine ⟨smallAdd _ _ t.1,?_⟩
  rw [addId H x t.1]
  exact joinSmall t.2 (mapFin x t.2)
theorem powerFin {H : Pred ι} (h : small H) : small (power H) :=
  (recH h stage ⟨nec% (start (ι := ι)),nec% (next (ι := ι))⟩).2


theorem contains {H : Pred ι} (h : small H) (Y : Pred ι) (i : inside H Y) :
    ∃ Z, power H Z ∧ ∀ x, Z x ↔ Y x := by
  obtain ⟨Z,z,a⟩ := allParts Y h
  exact ⟨Z,z,fun x => ⟨fun t => ((a x).mp t).2,fun t => (a x).mpr ⟨i x t,t⟩⟩⟩
theorem unique {H : Pred ι} (h : small H) (Y : Pred ι) (i : inside H Y) :
    ∃ Z, (power H Z ∧ ∀ x, Z x ↔ Y x) ∧
      ∀ Z', (power H Z' ∧ ∀ x, Z' x ↔ Y x) → Z' = Z := by
  obtain ⟨Z,z,a⟩ := contains h Y i
  exact ⟨Z,⟨z,a⟩,fun _ k => extH k.1.1 z.1 (fun x => (k.2 x).trans (a x).symm)⟩

#classicism_check upInside toPower extH restrictZero restrictAdd restrictNow allParts mapEmpty mapInsert mapZ mapS mapFin powerEmpty emptyId powerInsert addId start next powerFin contains unique
#classicism_types upInside toPower extH restrictZero restrictAdd restrictNow allParts mapEmpty mapInsert mapZ mapS mapFin powerEmpty emptyId powerInsert addId start next powerFin contains unique
end Classicism.FinPower
