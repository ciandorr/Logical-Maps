import Classicism.Paper
import Classicism.Background.Rigidity
import Classicism.Background.Arithmetic

/-!
# The finiteness principles of the map's category `rigidity`

Finite Rigidity and its variants (7 December 2026): every rigid, weakly rigid, inextensible
or weakly inextensible relation is finite, `Finite(F)` being the Background's
`finite-relations` (`FiniteRel`, `Background/Arithmetic.lean`), with their necessitations.
The other principles of the category (Tame Rigidity, Rigid Power, …) are in
`Principles/Comprehension.lean`.

Each is stated here for properties, `F : σ → t`, with a Ty-parameter `σ`. The map's
principle is over relations `F^{σ̄t}` with any finite argument tuple `σ̄`, the empty one
(propositions) included, with `𝟎`, `Suc` and `FiniteCardinality` taken at `σ̄`; that is the
principle's **list form**, `P.X.listQuoted σs`, the statement vectorized along `σ ↦ σs`
(`Tools/Schema.lean`, *List forms*): a quantifier over `σ` becomes a block of quantifiers
and identity at `σ` the conjunction of the identities, so `ū ≠ ȳ` is `¬⋀ᵢ uᵢ = yᵢ` as the
Background has it. The map's `lean_def` is the list schema, `P.X.listSchemaIn`.
-/

namespace Classicism.P

/-- `finite-rigidity-r` at `σ`: every rigid property of entities of type `σ` is finite. -/
def FiniteRigidity (σ : Type) [Ty σ] : Prop := ∀ F : σ → Prop, Rigid F → FiniteRel F
/-- `necessary-finite-rigidity-r` at `σ`: the instance boxed. -/
def NecFiniteRigidity (σ : Type) [Ty σ] : Prop := □ (FiniteRigidity σ)

/-- `finite-weak-rigidity-r` at `σ`: every weakly rigid property is finite. -/
def FiniteWeakRigidity (σ : Type) [Ty σ] : Prop := ∀ F : σ → Prop, WeaklyRigid F → FiniteRel F
/-- `necessary-finite-weak-rigidity-r` at `σ`: the instance boxed. -/
def NecFiniteWeakRigidity (σ : Type) [Ty σ] : Prop := □ (FiniteWeakRigidity σ)

/-- `finite-inextensibility-r` at `σ`: every inextensible property is finite. -/
def FiniteInextensibility (σ : Type) [Ty σ] : Prop :=
  ∀ F : σ → Prop, Inextensible F → FiniteRel F
/-- `necessary-finite-inextensibility-r` at `σ`: the instance boxed. -/
def NecFiniteInextensibility (σ : Type) [Ty σ] : Prop := □ (FiniteInextensibility σ)

/-- `finite-weak-inextensibility-r` at `σ`: every weakly inextensible property is finite. -/
def FiniteWeakInextensibility (σ : Type) [Ty σ] : Prop :=
  ∀ F : σ → Prop, WeaklyInextensible F → FiniteRel F
/-- `necessary-finite-weak-inextensibility-r` at `σ`: the instance boxed. -/
def NecFiniteWeakInextensibility (σ : Type) [Ty σ] : Prop := □ (FiniteWeakInextensibility σ)

end Classicism.P

-- cloud/l1-principles (11 December 2026)
namespace Classicism.P

/-- `finitude-r` at `σ`: the universal property of entities of type `σ` is finite,
`Finite(λx.⊤)`. Its list form is the map's principle, every tuple of types. -/
def Finitude (σ : Type) [Ty σ] : Prop := FiniteRel (fun _ : σ => True)
/-- `finitude-r`, form `necessitated`: `□Finite(λx.⊤)`. -/
def FinitudeNecessitated (σ : Type) [Ty σ] : Prop := □ (Finitude σ)

/-- `finitude-r` from its necessitated form, by `T`. -/
theorem Finitude.of_necessitated {σ : Type} [Ty σ] : FinitudeNecessitated σ → Finitude σ :=
  box_elim

end Classicism.P
