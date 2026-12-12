import Classicism.Certified.Schemas
import Classicism.Results.Records.L5
import Classicism.Results.Other.L5Witnesses
import Classicism.Results.Other.L5Forcing
import Classicism.Tools.Audit

/-!
# The L5 records, as entailments

Every record theorem of `Results/Records/L5.lean`, checked by the gate and the type-system check,
derived in the object language by the translator and read as an entailment between schemas
(`foo.entails`, and `foo.listEntails` with a Ty-parameter), as `Certified/L4.lean` does; and the
shallow lemmas behind the Maximalism and Forcing Possibilism incompatibilities
(`Results/Other/L5Witnesses.lean`, `Results/Other/L5Forcing.lean`), checked by the gate and the
type-system check (their derivations are made there by `#classicism_derive`).
-/

#classicism_audit Classicism.Results.Records.L5
#classicism_types_audit Classicism.Results.Records.L5

set_option maxHeartbeats 0 in
#classicism_entails_audit Classicism.Results.Records.L5

#classicism_check Classicism.topAtom_selfAtoms_contra Classicism.topAtom_necSelfAtoms_contra
  Classicism.topAtom_necSelfStrongAtoms_contra Classicism.L5Forcing.mp_atomlessness_contra
#classicism_types Classicism.topAtom_selfAtoms_contra Classicism.topAtom_necSelfAtoms_contra
  Classicism.topAtom_necSelfStrongAtoms_contra Classicism.L5Forcing.mp_atomlessness_contra
