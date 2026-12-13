import FailedCell
namespace Classicism.FiniteGuard
open FinHist FinPower FailedCell
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
def one (Y : Pred σ) (x : σ) := Y x ∧ ∀ y, Y y → y = x
def named (H : Pred (Pred σ)) (x : σ) := ∃ Y, H Y ∧ one Y x
def collect (H : Pred (Pred σ)) := ∃ J, small J ∧ ∀ x, J x ↔ named H x

theorem zero : collect (nilH : Pred (Pred σ)) :=
  ⟨nilH,smallZero,fun _ => ⟨False.elim,fun j => j.elim fun _ h => h.1⟩⟩
theorem next (H : Pred (Pred σ)) (Y : Pred σ) (h : collect H) : collect (addH H Y) := by
  obtain ⟨J,j,b⟩ := h
  em_cases k : ∃ x, one Y x
  · obtain ⟨x,t⟩ := k
    refine ⟨addH J x,smallAdd _ _ j,?_⟩
    intro y
    constructor
    · rintro (u|u)
      · obtain ⟨Z,r,s⟩ := (b y).mp u
        exact ⟨Z,Or.inl r,s⟩
      · rw [u]
        exact ⟨Y,Or.inr rfl,t⟩
    · rintro ⟨Z,(v|v),s⟩
      · exact Or.inl ((b y).mpr ⟨Z,v,s⟩)
      · rw [v] at s
        exact Or.inr (t.2 y s.1)
  · refine ⟨J,j,?_⟩
    intro y
    constructor
    · intro u
      obtain ⟨Z,r,s⟩ := (b y).mp u
      exact ⟨Z,Or.inl r,s⟩
    · rintro ⟨Z,(v|v),s⟩
      · exact (b y).mpr ⟨Z,v,s⟩
      · rw [v] at s
        exact False.elim (k ⟨y,s⟩)
theorem nameOutputs {H : Pred (Pred σ)} (h : small H) : collect H :=
  recH h collect ⟨nec% (zero (σ := σ)),nec% (next (σ := σ))⟩

def guard (v : Prop) (P : Pred Prop) := v ∧ ∀ q, P q → q
theorem freeze (H : Pred Prop) (h : small H) (v : Prop) (u : v) :
    ∃ p, p ∧ □ (p → v) ∧ ∀ q, H q → q → □ (p → q) := by
  obtain ⟨P,p,a⟩ := allParts (fun q => q) h
  refine ⟨guard v P,⟨u,fun q k => ((a q).mp k).2⟩,
    nec% (show guard v P → v from And.left),?_⟩
  intro q k w
  exact modal_K _ _ (nec% (show P q → guard v P → q from fun j b => b.2 q j))
    (immOf p.1 q ((a q).mpr ⟨k,w⟩))

def field (p : Prop) (U V : Pred (Pred σ)) (x : σ) :=
  p ∧ (∀ Y, U Y → Y x) ∧ ∀ Y, V Y → ¬ Y x
def status (H U V : Pred (Pred σ)) (x : σ) :=
  small U ∧ small V ∧ shared H (fun Y => Y x) U ∧ shared H (fun Y => ¬Y x) V
def guards (H : Pred (Pred σ)) (p : Prop) (x : σ) (q : Prop) :=
  ∃ U V, status H U V x ∧ q = field p U V x

theorem guardExists {H : Pred (Pred σ)} (h : small H) (p : Prop) (x : σ) :
    ∃ q, guards H p x q := by
  obtain ⟨U,u,k⟩ := allParts (fun Y => Y x) h
  obtain ⟨V,v,l⟩ := allParts (fun Y => ¬Y x) h
  exact ⟨field p U V x,U,V,⟨u.1,v.1,k,l⟩,rfl⟩

theorem guardUnique (H : Pred (Pred σ)) (p : Prop) (x : σ) (q r : Prop)
    (u : guards H p x q) (v : guards H p x r) : q = r := by
  obtain ⟨A,B,h,rfl⟩ := u
  obtain ⟨C,D,k,rfl⟩ := v
  have i := extH h.1 k.1 (fun Y => (h.2.2.1 Y).trans (k.2.2.1 Y).symm)
  have j := extH h.2.1 k.2.1 (fun Y => (h.2.2.2 Y).trans (k.2.2.2 Y).symm)
  rw [i,j]
theorem exactTest (H : Pred (Pred σ)) (p : Prop) (x : σ) (q : Prop)
    (h : guards H p x q) (u : p) :
    q ∧ □ (q → p) ∧ ∀ Y, H Y → (Y x → □ (q → Y x)) ∧ (¬Y x → □ (q → ¬Y x)) := by
  obtain ⟨A,B,t,rfl⟩ := h
  refine ⟨⟨u,fun Y b => ((t.2.2.1 Y).mp b).2,fun Y b => ((t.2.2.2 Y).mp b).2⟩,
    nec% (show field p A B x → p from And.left),?_⟩
  intro Y b
  exact ⟨fun v => modal_K _ _ (nec% (show A Y → field p A B x → Y x from
    fun i m => m.2.1 Y i)) (immOf t.1 Y ((t.2.2.1 Y).mpr ⟨b,v⟩)),
    fun v => modal_K _ _ (nec% (show B Y → field p A B x → ¬Y x from
    fun i m => m.2.2 Y i)) (immOf t.2.1 Y ((t.2.2.2 Y).mpr ⟨b,v⟩))⟩

#classicism_check zero next nameOutputs freeze guardExists guardUnique exactTest
#classicism_types zero next nameOutputs freeze guardExists guardUnique exactTest
end Classicism.FiniteGuard
