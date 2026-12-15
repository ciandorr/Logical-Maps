import Space
namespace Priority
open Word Letter

def cat (w : Word) : Word → Word
  | root => w
  | snoc v l => snoc (cat w v) l

theorem root_cat (w : Word) : cat root w = w := by
  induction w with
  | root => rfl
  | snoc w l ih => simp [cat, ih]

theorem cat_assoc (u v w : Word) : cat (cat u v) w = cat u (cat v w) := by
  induction w with
  | root => rfl
  | snoc w l ih => simp [cat, ih]

theorem run_cat {A : Type} (d : Step A) (x : A) (u v : Word) :
    run d x (cat u v) = run d (run d x u) v := by
  induction v with
  | root => rfl
  | snoc v l ih => simp [cat, run, ih]

theorem OnTree.all {P : Word → Prop} (h : ∀ w, P w) : OnTree P :=
  ⟨fun _ => True, ⟨trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => ⟨0, fun _ _ => trivial⟩⟩, fun w _ => h w⟩

theorem Broad.suffix {T : Word → Prop} (h : Broad T) {w : Word} (hw : T w) :
    Broad (fun v => T (cat w v)) :=
  ⟨hw, fun v l => h.prefix_closed (cat w v) l,
   fun v => h.returns (cat w v), fun v => h.enters (cat w v)⟩

-- An admissible raw profile is an output of a state system obeying the three laws.
-- Taking the system of all residuals recovers the word-profile presentation.
structure Profile (Y : Type) where
  read : Word → Y
  witness : ∃ (S : Type) (d : Step S) (s : S) (out : S → Y),
    Laws d ∧ ∀ w, read w = out (run d s w)

namespace Profile
variable {Y S : Type}
def gen {d : Step S} (law : Laws d) (out : S → Y) (s : S) : Profile Y :=
  ⟨fun w => out (run d s w), S, d, s, out, law, fun _ => rfl⟩

theorem ext {p q : Profile Y} (h : ∀ w, p.read w = q.read w) : p = q := by
  cases p; cases q; congr; exact funext h

def shift (p : Profile Y) (w : Word) : Profile Y :=
  ⟨fun v => p.read (cat w v), by
    obtain ⟨S, d, s, out, law, eq⟩ := p.witness
    exact ⟨S, d, run d s w, out, law, fun v => by rw [eq, run_cat]⟩⟩

def step (p : Profile Y) (l : Letter) := p.shift (snoc root l)

theorem step_gen {d : Step S} (law : Laws d) (out : S → Y) (s : S) (l : Letter) :
    step (gen law out s) l = gen law out (d s l) := by
  apply ext; intro v
  change out (run d s (cat (snoc root l) v)) = out (run d (d s l) v)
  rw [run_cat]; rfl

theorem run_shift (p : Profile Y) (w : Word) : run step p w = p.shift w := by
  induction w with
  | root => apply ext; intro v; simp [run, shift, root_cat]
  | snoc w l ih =>
    rw [run, ih]
    apply ext; intro v
    change p.read (cat w (cat (snoc root l) v)) = p.read (cat (snoc w l) v)
    rw [← cat_assoc]; rfl

theorem laws (Y : Type) : Laws (@step Y) := by
  constructor
  · intro p
    obtain ⟨S,d,s,out,h,e⟩ := p.witness
    rw [show p = gen h out s from ext e]
    obtain ⟨i, hi⟩ := h.bound s
    exact ⟨i, fun l hl => by rw [step_gen, hi l hl]⟩
  · intro p i n
    obtain ⟨S,d,s,out,h,e⟩ := p.witness
    rw [show p = gen h out s from ext e, step_gen, step_gen, h.undo]
  · intro p i n l hi
    obtain ⟨S,d,s,out,h,e⟩ := p.witness
    rw [show p = gen h out s from ext e, step_gen, step_gen, h.lower s i n l hi]

def same (x y : Profile Y) := OnTree fun w => x.read w = y.read w
def setoid (Y : Type) : Setoid (Profile Y) where
  r := same
  iseqv := ⟨fun _ => OnTree.all (fun _ => rfl),
    fun h => OnTree.mono h (fun _ e => e.symm),
    fun h k => (OnTree.and h k).mono (fun _ e => e.1.trans e.2)⟩

abbrev Class (Y : Type) := Quotient (setoid Y)
def proj (x : Profile Y) : Class Y := Quotient.mk _ x

theorem proj_eq {x y : Profile Y} : proj x = proj y ↔ same x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def view : Class Y → Y := Quotient.lift (fun p : Profile Y => p.read root)
  (by
    intro p q h
    obtain ⟨T, b, e⟩ := (show same p q from h)
    exact e _ b.start)

@[simp] theorem view_proj (p : Profile Y) : view (proj p) = p.read root := rfl

theorem cls (Y : Type) : Classes (@step Y) proj := by
  constructor
  · intro y; exact Quotient.exists_rep y
  · intro x y h
    obtain ⟨T, b, e⟩ := proj_eq.mp h
    refine ⟨T,b,?_⟩
    intro w hw
    rw [run_shift, run_shift, proj_eq]
    exact ⟨_, b.suffix hw, fun v hv => e (cat w v) hv⟩

theorem sep (p q : Profile Y)
    (h : OnTree fun w => proj (run step p w) = proj (run step q w)) :
    proj p = proj q := by
  apply proj_eq.mpr
  apply h.mono
  intro w hw
  rw [run_shift, run_shift] at hw
  exact congrArg view hw

def const (y : Y) : Profile Y :=
  gen Space.one.law (fun _ => y) ()
end Profile

def rel (A : Space) : Space where
  Raw := Profile (A.Dom → Prop)
  Dom := Profile.Class (A.Dom → Prop)
  d := Profile.step
  q := Profile.proj
  law := Profile.laws _
  cl := Profile.cls _
  sep := Profile.sep
  inh := ⟨Profile.const (fun _ => True)⟩

def extn {A : Space} (x : (rel A).Dom) : A.Dom → Prop := Profile.view x
def uniform {A : Space} (f : A.Dom → Prop) : (rel A).Dom := Profile.proj (Profile.const f)

theorem ext_uniform {A : Space} (f : A.Dom → Prop) : extn (A := A) (uniform (A := A) f) = f := rfl

theorem read_run {A : Space} (x : Profile (A.Dom → Prop)) (w : Word) :
    extn (A := A) ((rel A).q (run (rel A).d x w)) = x.read w := by
  change Profile.view (Profile.proj (run Profile.step x w)) = _
  rw [Profile.run_shift]; rfl
end Priority
