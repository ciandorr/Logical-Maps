import Classicism.StrongPossibility.ParameterFreeTerm

/-! The closed pure term `C : t → t → t` of `writeups/parameter-free-separation.md` (the
coding-property design), and the term `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)` built from it
(`background/russell-myhill.md`), written in the deep syntax. Every piece is a pure formula,
polymorphic in the context, so that the same definitions can be used under binders. `AW` and
`NoReturn` are those of `ParameterFreeTerm.lean`. The names follow the write-up:

* `Anchor(q) := ¬q ∧ ¬AW(¬q) ∧ ∀r. r → □(¬q → ◇r)`;
* `Seen(q) := ∀y. □(Anchor(q) → □(q → y)) → □(q → y)`;
* `Old(q) := Seen(q) ∧ ∀q'. Seen(q') → □(q' → q)`;
* `Recorder(q) := AW(¬q)`;
* `WhenNext(q,p) := ∀y. ◇(q ∧ y) → ◇(q ∧ p ∧ ◇y)`;
* `Fits(p,q) := □(Recorder(q) → WhenNext(q,p)) ∧
    ∀p'. □(Recorder(q) → WhenNext(q,p')) → □(q ∧ p → p')`;
* `C(p,q) := NoReturn ∧ Old(q) ∧ Fits(p,q)`;
* `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)`.

`code p q` is the body of `C` with its arguments substituted; the closed term is
`codeTerm := λp q. code p q`. -/

namespace Classicism.Meta.StrongPossibility.Coding

open Term
open Classicism.Meta.StrongPossibility.ParamFree (P Tst Fam aw noReturn)

variable {Sig : Signature} {Γ : Ctx}

def anchor (q : Formula Sig Γ) : Formula Sig Γ :=
  conj (neg q) (conj (neg (aw (neg q)))
    (forall' (σ := P) (imp v0 (box (imp (neg q.weaken) (dia v0))))))

def seen (q : Formula Sig Γ) : Formula Sig Γ :=
  forall' (σ := P) (imp (box (imp (anchor q.weaken) (box (imp q.weaken v0))))
    (box (imp q.weaken v0)))

def old (q : Formula Sig Γ) : Formula Sig Γ :=
  conj (seen q) (forall' (σ := P) (imp (seen v0) (box (imp v0 q.weaken))))

def recorder (q : Formula Sig Γ) : Formula Sig Γ := aw (neg q)

def whenNext (q p : Formula Sig Γ) : Formula Sig Γ :=
  forall' (σ := P) (imp (dia (conj q.weaken v0))
    (dia (conj (conj q.weaken p.weaken) (dia v0))))

def fits (p q : Formula Sig Γ) : Formula Sig Γ :=
  conj (box (imp (recorder q) (whenNext q p)))
    (forall' (σ := P) (imp (box (imp (recorder q.weaken) (whenNext q.weaken v0)))
      (box (imp (conj q.weaken p.weaken) v0))))

/-- The body of `C`. -/
def code (p q : Formula Sig Γ) : Formula Sig Γ := conj noReturn (conj (old q) (fits p q))

/-- The closed pure term `C : t → t → t`. -/
def codeTerm : Term Sig [] (.rel (P ⇒ P ⇒ RTy.t)) := .lam (.lam (code v1 v0))

/-- `∃pq. C(p,q)`. -/
def someCode : Formula Sig Γ := exists' (σ := P) (exists' (σ := P) (code v1 v0))

/-- The body of `Q`: `∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)`. -/
def body (F : Term Sig Γ Tst) : Formula Sig Γ :=
  exists' (σ := P) (exists' (σ := P)
    (conj (code v1 v0) (dia (conj v0 (neg (.app F.weaken.weaken v1))))))

/-- The closed pure term `Q`. -/
def op : Term Sig [] Fam := .lam (body v0)

/-- `(Φ) ∃q. C(A,q) ∧ ◇(q ∧ B)`. -/
def phi (A B : Sentence Sig) : Sentence Sig :=
  exists' (σ := P) (conj (code A.close v0) (dia (conj v0 B.close)))

/-- `(Ψ) ∀pq. C(p,q) → □(q → p = A)`. -/
def psi (A : Sentence Sig) : Sentence Sig :=
  forall' (σ := P) (forall' (σ := P) (imp (code v1 v0) (box (imp v0 (eq' v1 A.close)))))

/-- The terms in every signature are the pure terms read into that signature. -/
theorem op_ofPure : (op (Sig := Sig)) = ofPure (op (Sig := Signature.pure)) := rfl
theorem codeTerm_ofPure : (codeTerm (Sig := Sig)) = ofPure (codeTerm (Sig := Signature.pure)) := rfl

end Classicism.Meta.StrongPossibility.Coding
