import Classicism.Results.Records.Box5
import Classicism.Tools.QuoteTerm
import Classicism.Tools.Translate

/-! The guard lemma for an arbitrary operator `Q : (t → t) → t`, the type of the
parameter-free term of `writeups/parameter-free-separation.md`. The statements are
those of `Unary.lean`, retyped: here a tester is a property of propositions and the
diagonal is a proposition. Nothing in this file depends on which operator `Q` is. The
guard `K` and the two reflection lemmas are restated here (from `Unary.lean` and
`Permanent.lean`) so that this development does not depend on the unary files. -/

namespace Classicism.Proofs.ParamFreeSP

open Classicism.P Classicism.Paper

/-- A strongly possible implication between identities holds here. -/
theorem reflect_identity_implication {σ τ : Type} [Ty σ] [Ty τ] (x y : σ) (u v : τ)
    (visit : DiaNe (x = y → u = v)) (same : x = y) : u = v := by
  apply (em (u = v)).elim id
  intro distinct
  exact (visit ⟨u ≠ v, distinct, modal_K _ _ (nec% (fun (h : x = y)
    (possible : ◇ (u ≠ v)) (clause : x = y → u = v) =>
      ne_of_dia_ne u v possible (clause h))) (necessity_of_identity x y same)⟩).elim

/-- The guard `K`: every distinction between individuals can become necessary. -/
def permanent : Prop := ∀ x y : e, x ≠ y → ◇ (□ (x ≠ y))

/-- `◇≠K → K`. -/
theorem reflect_permanent : DiaNe permanent → permanent :=
  fun visit x y distinct => dia_dia _ (dia_mono _ _
    (nec% (fun (h : ◇ (x ≠ y) ∧ permanent) => h.2 x y (ne_of_dia_ne x y h.1)))
    (diaNe_char permanent (x ≠ y) visit distinct))

abbrev Tester := Prop → Prop
abbrev Family := Tester → Prop

/-- The Russell–Myhill property `R_Q := λp. ∃F. p = QF ∧ ¬Fp`. -/
def russell (Q : Family) (p : Prop) : Prop :=
  ∃ F : Tester, Q F = p ∧ ¬ F p

/-- The diagonal `QR_Q`. -/
def diagonal (Q : Family) : Prop := Q (russell Q)

/-- `Ψ_J := ∀F. QF = QR_Q → □(J → F(QR_Q))`. -/
def guarded (Q : Family) (g : Prop) : Prop :=
  ∀ F : Tester, Q F = diagonal Q → □ (g → F (diagonal Q))

/-- (RM): the diagonal has the Russell–Myhill property. -/
theorem russell_witness (Q : Family) : russell Q (diagonal Q) :=
  (em (russell Q (diagonal Q))).elim id fun h =>
    False.elim (h ⟨russell Q, rfl, h⟩)

/-- Each instance of the guarded law is an implication between identities, so
the whole law reflects from a strongly possible visit. -/
theorem reflect_guarded (Q : Family) (g : Prop) : DiaNe (guarded Q g) → guarded Q g :=
  fun visit F => reflect_identity_implication _ _ _ True
    (diaNe_mono _ _ (nec% (fun (endpoint : guarded Q g) => endpoint F)) visit)

/-- Where the guard holds, the law says that every tester which names the
diagonal accepts it. The Russell witness names it and rejects it. -/
theorem guarded_excludes (Q : Family) (g : Prop) : guarded Q g → ¬ g :=
  fun law hg => (russell_witness Q).elim fun F h =>
    h.2 ((box_elim (law F h.1)) hg)

/-- The Guard Lemma: `◇≠Ψ_J → ¬J`. -/
theorem excludes_guard (Q : Family) (g : Prop) : DiaNe (guarded Q g) → ¬ g :=
  fun visit => guarded_excludes Q g (reflect_guarded Q g visit)

/-- The two strongly possible laws give opposite answers about permanence here. -/
theorem permanent_contradiction (Q : Family) :
    DiaNe permanent → DiaNe (guarded Q permanent) → False :=
  fun visit guard => excludes_guard Q permanent guard (reflect_permanent visit)

/-- Name the guard law as a function so the quoted theorem applies to its
ordinary application in every ambient signature. -/
theorem permanent_returns (Q : Family) (H : Prop → Prop) (same : H = guarded Q) :
    DiaNe permanent → DiaNe (H permanent) → False :=
  same.symm ▸ permanent_contradiction Q

end Classicism.Proofs.ParamFreeSP

#classicism_quote_term Classicism.Proofs.ParamFreeSP.guarded Classicism.Proofs.ParamFreeSP.permanent
#classicism_derive Classicism.Proofs.ParamFreeSP.reflect_identity_implication
#classicism_derive Classicism.Proofs.ParamFreeSP.reflect_permanent
#classicism_derive Classicism.Proofs.ParamFreeSP.russell_witness
#classicism_derive Classicism.Proofs.ParamFreeSP.reflect_guarded Classicism.Proofs.ParamFreeSP.guarded_excludes
#classicism_derive Classicism.Proofs.ParamFreeSP.excludes_guard
#classicism_derive Classicism.Proofs.ParamFreeSP.permanent_contradiction
#classicism_derive Classicism.Proofs.ParamFreeSP.permanent_returns
