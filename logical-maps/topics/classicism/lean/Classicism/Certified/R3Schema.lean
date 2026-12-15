import Classicism.Principles.R3
import Classicism.Certified.Schemas
import Classicism.Syntax.Pure

/-!
# The GLB forms of Countable Boolean Completeness, quoted

Their schemas (`P.X.quoted`, `P.X.schema`, `P.X.schemaIn`), declared here rather than in
`Certified/Schemas.lean` so that the library above it need not be rebuilt. Claude Opus 5.5
(Anthropic), prompted by Cian Dorr, 12 December 2026.
-/

#classicism_schema
  Classicism.P.CountableBooleanCompletenessGLB Classicism.P.NecCountableBooleanCompletenessGLB

/-- The schema of `countable-boolean-completeness-r#glb` at every signature (as
`#classicism_schema_in` declares the others). -/
@[reducible] def Classicism.P.CountableBooleanCompletenessGLB.schemaIn {Sig : Classicism.Meta.Signature} :
    Classicism.Meta.AxiomSet Sig :=
  Classicism.Meta.AxiomSet.ofPure Classicism.P.CountableBooleanCompletenessGLB.schema

/-- The schema of `necessary-countable-boolean-completeness-r#glb` at every signature. -/
@[reducible] def Classicism.P.NecCountableBooleanCompletenessGLB.schemaIn {Sig : Classicism.Meta.Signature} :
    Classicism.Meta.AxiomSet Sig :=
  Classicism.Meta.AxiomSet.ofPure Classicism.P.NecCountableBooleanCompletenessGLB.schema
