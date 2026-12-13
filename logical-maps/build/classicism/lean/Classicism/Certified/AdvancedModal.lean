import Classicism.Results.Records.AdvancedModal
import Classicism.Tools.Check
import Classicism.Tools.TypeSystem
import Classicism.Tools.Schema
import Classicism.Certified.Schemas
import Classicism.Certified.Entailed

/-!
# The records about McKinsey, .2 and .3, certified

The gate and the type-system check over `Results/Records/AdvancedModal.lean`, and each of its
records derived in the object language and read as an entailment between schemas,
`foo.entails`, as `Entailed.lean` does for the other record files (kept apart, as
`Certified/Atoms.lean` is, so that those audits need not rerun).
-/

#classicism_audit Classicism.Results.Records.AdvancedModal
#classicism_types_audit Classicism.Results.Records.AdvancedModal

set_option maxHeartbeats 0 in
#classicism_entails_audit Classicism.Results.Records.AdvancedModal
