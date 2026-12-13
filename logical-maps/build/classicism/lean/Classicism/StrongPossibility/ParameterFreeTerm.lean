import Classicism.Syntax.Pure

/-! The parameter-free term `Q : (t → t) → t` of `writeups/parameter-free-separation.md`,
written in the deep syntax. Every piece is a pure formula, polymorphic in the context, so
that the same definitions can be used under binders. The names follow the write-up:

* `AW p := p ∧ ∀q. q → □(p → q)`;
* `NoReturn := ∃p. AW p ∧ □(◇p → p)`;
* `Source(p;a) := ◇(a ∧ p) ∧ ∀y. ◇(a ∧ y) → □(a ∧ p → ◇y)`;
* `AtSource(y;a) := ∃p. Source(p;a) ∧ ◇(a ∧ p ∧ y)`;
* `Single(a) := AW(¬a) ∧ ∃p. Source(p;a)`;
* `Paired(a) := ¬a ∧ ¬AW(¬a) ∧ (∀q. q → □(¬a → ◇q)) ∧ ∃p. Source(p;a)`;
* `Rec(a) := Single(a) ∨ Paired(a)`;
* `Flag(a) := ¬a ∧ □(a → □a) ∧ ¬Rec(a) ∧ ∀y. □(Rec(a) → □(a → y)) → □(a → y)`;
* `Code(p;a) := □(a ∧ p → NoReturn) ∧ □(Single(a) → AtSource(p;a)) ∧ □(Paired(a) → ¬AtSource(p;a))`;
* `Q := λF. NoReturn ∧ ∃a. Flag(a) ∧ ∃p. Code(p;a) ∧ ◇(a ∧ ¬Fp)`. -/

namespace Classicism.Meta.StrongPossibility.ParamFree

open Term

variable {Sig : Signature} {Γ : Ctx}

/-- Propositions, testers and the type of `Q`. -/
abbrev P : Ty := Ty.rel RTy.t
abbrev Tst : RTy := P ⇒ RTy.t
abbrev Fam : RTy := (Tst : Ty) ⇒ RTy.t

def aw (p : Formula Sig Γ) : Formula Sig Γ :=
  conj p (forall' (σ := P) (imp v0 (box (imp p.weaken v0))))

def noReturn : Formula Sig Γ :=
  exists' (σ := P) (conj (aw v0) (box (imp (dia v0) v0)))

def source (p a : Formula Sig Γ) : Formula Sig Γ :=
  conj (dia (conj a p)) (forall' (σ := P)
    (imp (dia (conj a.weaken v0)) (box (imp (conj a.weaken p.weaken) (dia v0)))))

def atSource (y a : Formula Sig Γ) : Formula Sig Γ :=
  exists' (σ := P) (conj (source v0 a.weaken) (dia (conj (conj a.weaken v0) y.weaken)))

def single (a : Formula Sig Γ) : Formula Sig Γ :=
  conj (aw (neg a)) (exists' (σ := P) (source v0 a.weaken))

def paired (a : Formula Sig Γ) : Formula Sig Γ :=
  conj (neg a) (conj (neg (aw (neg a))) (conj
    (forall' (σ := P) (imp v0 (box (imp (neg a.weaken) (dia v0)))))
    (exists' (σ := P) (source v0 a.weaken))))

def recorder (a : Formula Sig Γ) : Formula Sig Γ := disj (single a) (paired a)

def flag (a : Formula Sig Γ) : Formula Sig Γ :=
  conj (neg a) (conj (box (imp a (box a))) (conj (neg (recorder a))
    (forall' (σ := P) (imp (box (imp (recorder a.weaken) (box (imp a.weaken v0))))
      (box (imp a.weaken v0))))))

def code (p a : Formula Sig Γ) : Formula Sig Γ :=
  conj (box (imp (conj a p) noReturn)) (conj (box (imp (single a) (atSource p a)))
    (box (imp (paired a) (neg (atSource p a)))))

def body (F : Term Sig Γ Tst) : Formula Sig Γ :=
  conj noReturn (exists' (σ := P) (conj (flag v0) (exists' (σ := P)
    (conj (code v0 v1) (dia (conj v1 (neg (.app F.weaken.weaken v0))))))))

/-- The closed pure term `Q`. -/
def op : Term Sig [] Fam := .lam (body v0)

/-- The term in every signature is the pure term read into that signature. -/
theorem op_ofPure : (op (Sig := Sig)) = ofPure (op (Sig := Signature.pure)) := rfl

end Classicism.Meta.StrongPossibility.ParamFree
