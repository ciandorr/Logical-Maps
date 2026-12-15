import MixJoin
namespace Classicism.FiniteLift
open FinHist PersistentChain AmbientGap Heights MixJoin
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (E : σ → Pred σ) (H : Prop → Pred σ)
def equalAt (P : Pred σ) (y : σ) := ∀ z, P z ↔ E y z
def loc (P : Pred σ) (d : Prop) (y : σ) := d ∧ equalAt E P y
def covers (T : Pred (Pred σ)) :=
  ∀ d y, H d y → later d (∃ P, T P ∧ equalAt E P y)
def limits (P : Pred σ) (q : Prop) := ∀ d y, H d y → later (loc E P d y) q
def topAt (P : Pred σ) (q : Prop) :=
  limits E H P q ∧ ∀ r, limits E H P r → later q r
def ready (T : Pred (Pred σ)) := ∀ P, T P → ∃ q, topAt E H P q
def bound (T : Pred (Pred σ)) (U : Pred σ) :=
  ∀ P, T P → limits E H P (sub P U)
def collect (T : Pred (Pred σ)) :=
  ready E H T → ∃ S, bound E H T S ∧ ∀ U, bound E H T U → le S U
theorem none : collect E H nilH := by
  intro _
  exact ⟨nilH,fun _ t => False.elim t,fun U _ =>
    nec% (show sub nilH U from fun _ v => False.elim v)⟩
theorem widen (P U V : Pred σ) (s : le U V) (t : limits E H P (sub P U)) :
    limits E H P (sub P V) := by
  intro d y h
  exact mpG (mpG (carry (nec% (show sub U V → sub P U → sub P V from
    fun u v z w => u z (v z w)))) (carry s)) (t d y h)
theorem extend (T : Pred (Pred σ)) (P : Pred σ) (a : collect E H T) :
    collect E H (addH T P) := by
  intro k
  obtain ⟨S,b,u⟩ := a (fun Z t => k Z (Or.inl t))
  obtain ⟨q,l,w⟩ := k P (Or.inr rfl)
  let V := fun z => S z ∨ (q ∧ P z)
  refine ⟨V,?_,?_⟩
  · rintro Z (m|m)
    · exact widen E H Z S V (nec% (show sub S V from fun _ h => Or.inl h)) (b Z m)
    subst Z
    intro d y h
    exact mpG (carry (nec% (show q → sub P V from fun t _ v => Or.inr ⟨t,v⟩))) (l d y h)
  · intro U t
    have i := u U (fun Z x => t Z (Or.inl x))
    have j := w (sub P U) (t P (Or.inr rfl))
    exact modal_K _ _ (modal_K _ _ (nec% (show sub S U → (q → sub P U) → sub V U
      from fun f g z v => v.elim (f z) (fun h => g h.1 z h.2))) i) j
theorem assemble (T : Pred (Pred σ)) (f : small T) : collect E H T :=
  recH f (collect E H) ⟨nec% (none E H),nec% (extend E H)⟩

theorem bounding (T : Pred (Pred σ)) (U : Pred σ)
    (u : ∀ V, bits E H V → le V U) : bound E H T U := by
  intro P _ d y h
  exact modal_K _ _ (nec% (show sub (fun z => d ∧ E y z) U → loc E P d y → sub P U
    from fun s i z v => s z ⟨i.1,(i.2 z).mp v⟩)) (u _ ⟨d,y,h,rfl⟩)
theorem realize (T : Pred (Pred σ)) (f : small T) (c : covers E H T)
    (S : Pred σ) (s : bound E H T S) (V : Pred σ) (t : bits E H V) : le V S := by
  obtain ⟨d,y,h,rfl⟩ := t
  have l := liftOf f (fun P => loc E P d y → sub P S) (fun P b => s P b d y h)
  have a : (∀ P, T P → loc E P d y → sub P S) →
      (d → ∃ P, T P ∧ equalAt E P y) → sub (fun z => d ∧ E y z) S := by
    intro u v z b
    obtain ⟨P,i,m⟩ := v b.1
    exact u P i ⟨b.1,m⟩ z ((m z).mpr b.2)
  exact modal_K _ _ (modal_K _ _ (nec% a) l) (c d y h)
theorem build (T : Pred (Pred σ)) (f : small T) (c : covers E H T) (r : ready E H T) :
    ∃ S, ambient (bits E H) S := by
  obtain ⟨S,b,m⟩ := assemble E H T f r
  exact ⟨S,realize E H T f c S b,fun U u => m U (bounding E H T U u)⟩
def same (P S : Pred σ) := ∀ z, P z ↔ S z
theorem project (l : live E H) (a : apart E H) (S : Pred σ) (s : ambient (bits E H) S)
    (P : Pred σ) : topAt E H P ((∃ z, S z) ∧ same P S) := by
  have b := exactOn E H S s a
  have k := outer E H S s l
  constructor
  · intro d y h
    exact modal_K _ _ (nec% (show (d → (∃ z, S z) ∧ (∀ z, S z ↔ E y z)) →
      loc E P d y → (∃ z, S z) ∧ same P S from fun u t =>
        ⟨(u t.1).1,fun z => (t.2 z).trans ((u t.1).2 z).symm⟩))
      (both (k.1 d y h) (b d y h))
  · intro r t
    have v : ceiling H (same P S → r) := by
      intro d y h
      exact modal_K _ _ (modal_K _ _ (nec% (show (d → (∀ z, S z ↔ E y z)) →
        (loc E P d y → r) → d → same P S → r from fun u j m w =>
          j ⟨m,fun z => (w z).trans (u m z)⟩)) (b d y h)) (t d y h)
    exact modal_K _ _ (nec% (show ((∃ z, S z) → same P S → r) →
      (∃ z, S z) ∧ same P S → r from fun u j => u j.1 j.2)) (k.2 _ v)
theorem criterion (l : live E H) (a : apart E H) (T : Pred (Pred σ)) (f : small T)
    (c : covers E H T) : (∃ S, ambient (bits E H) S) ↔ ready E H T := by
  constructor
  · rintro ⟨S,s⟩ P _
    exact ⟨_,project E H l a S s P⟩
  exact build E H T f c

#classicism_check none widen extend assemble bounding realize build project criterion
#classicism_types none widen extend assemble bounding realize build project criterion
end Classicism.FiniteLift
