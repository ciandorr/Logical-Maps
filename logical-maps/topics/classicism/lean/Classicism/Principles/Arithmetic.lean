import Classicism.Paper
import Classicism.Background.Rigidity
import Classicism.Background.Arithmetic

/-!
# Principles of the map's category `mathematical-contingency`

Arithmetic Necessitism, at a type `σ`, with its Barton–Goodsell form `distinctness`, with the finite cardinalities of the Background
(`Background/Arithmetic.lean`) as the numbers `ℕ_σ`; its antecedent's `I*_σ` is `Classicism.IStar`,
defined there since 24 November 2026, with Potential Infinity, of which it is a form. The Necessity of Arithmetic is a schema
over arithmetical sentences, in `Certified/Arithmetic.lean`. See `Classicism/Principles.lean`
for how a principle is stated and where its forms go.
-/

namespace Classicism.P
open Classicism.Paper

/-- `arithmetic-necessitism` at `σ`: `□I*_σ → Rigid(ℕ_σ)`, given that necessarily zero is
not a successor and successor is injective on numbers, the numbers at `σ` form a rigid
property. (Until 30 November 2026 the official form was Barton and Goodsell's, below.) -/
def ArithmeticNecessitism (σ : Type) [Ty σ] : Prop :=
  □ (IStar σ) → Rigid (FiniteCardinality (σ := σ))

/-- `arithmetic-necessitism`, form `distinctness`: Barton and Goodsell's First-Order Arithmetic
Necessitism, `□I*_σ → Rigid(ℕ_σ) ∧ ∀m n ∈ ℕ_σ. m ≠ n → □ m ≠ n`, which adds that the numbers
are necessarily distinct. -/
def ArithmeticNecessitismDistinctness (σ : Type) [Ty σ] : Prop :=
  □ (IStar σ) →
    Rigid (FiniteCardinality (σ := σ)) ∧
      ∀ m n : (σ → Prop) → Prop, FiniteCardinality m → FiniteCardinality n → m ≠ n → □ (m ≠ n)

/-- `arithmetic-necessitism` to its form `distinctness`: given `□I*_σ`, distinct numbers are
necessarily distinct by Goodsell's Lemma 4 (`finiteCardinality_nd`). -/
theorem ArithmeticNecessitism.to_distinctness {σ : Type} [Ty σ] :
    ArithmeticNecessitism σ → ArithmeticNecessitismDistinctness σ := fun h hI =>
  ⟨h hI, fun m n hm hn => finiteCardinality_nd hI m hm n hn⟩

/-- `arithmetic-necessitism` from its form `distinctness`: drop the second conjunct. -/
theorem ArithmeticNecessitism.of_distinctness {σ : Type} [Ty σ] :
    ArithmeticNecessitismDistinctness σ → ArithmeticNecessitism σ := fun h hI => (h hI).1

end Classicism.P
