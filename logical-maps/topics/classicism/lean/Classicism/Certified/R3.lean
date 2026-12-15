import Classicism.Certified.R3Schema
import Classicism.Tools.Check
import Classicism.Tools.TypeSystem
import Classicism.Tools.Schema
import Classicism.Certified.Schemas
import Classicism.Certified.Entailed

/-!
# The GLB forms of Countable Boolean Completeness, certified

The gate and the type-system check over `Principles/R3.lean`, and its equivalences derived in
the object language and read as entailments between schemas (`foo.entails`), kept apart as
`Certified/AdvancedModal.lean` is. Claude Opus 5.5 (Anthropic), prompted by Cian Dorr,
12 December 2026.
-/

#classicism_audit Classicism.Principles.R3
#classicism_types_audit Classicism.Principles.R3

set_option maxHeartbeats 0 in
#classicism_entails_audit Classicism.Principles.R3
