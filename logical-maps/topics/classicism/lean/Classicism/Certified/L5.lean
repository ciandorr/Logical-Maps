import Classicism.Certified.Schemas
import Classicism.Results.Records.L5
import Classicism.Tools.Audit

/-!
# The L5 records, as entailments

Every record theorem of `Results/Records/L5.lean`, checked by the gate and the type-system check,
derived in the object language by the translator and read as an entailment between schemas
(`foo.entails`, and `foo.listEntails` with a Ty-parameter), as `Certified/L4.lean` does.
-/

#classicism_audit Classicism.Results.Records.L5
#classicism_types_audit Classicism.Results.Records.L5

set_option maxHeartbeats 0 in
#classicism_entails_audit Classicism.Results.Records.L5
