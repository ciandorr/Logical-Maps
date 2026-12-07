import Classicism.Map
import Lean.Util.FoldConsts

/-! Check that both public certificates go through the term `Q := λF. ∃pq. C(p,q) ∧ ◇(q ∧ ¬Fp)`
built from the coding term `C`: its separation property (`Coding.canonical_separation`,
derived from the coding property of `C` through the model `O⟨A⟩`), the Descriptive Sum Lemma
and the two pure licences `K` and `Ψ_K`; that they use nothing from the earlier
parameter-free term (`ParamFree.op`, its flags, recorder pairs and world beneath); and that
they use nothing from the earlier unary proof. Run `lake env lean scripts/StrongPossibility.lean`. -/

open Lean

private def libraryDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Classicism).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

private def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Follow proof bodies throughout the library, including private helpers. -/
private partial def dependencies (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then dependencies env rest seen
    else
      let body := (env.find? n).bind fun c => c.value? (allowOpaque := true)
      let next := body.map (fun e => e.getUsedConstants.toList.filter (libraryDecl env))
      dependencies env (next.getD [] ++ rest) (seen.insert n)

/-- The modules of the earlier unary proof. -/
private def unaryModule (m : Name) : Bool :=
  let s := m.toString
  ["Classicism.StrongPossibility.Unary", "Classicism.StrongPossibility.Permanent",
    "Classicism.StrongPossibility.DoubleCover"].any (s.startsWith ·)

run_cmd
  let shared := [``Classicism.Meta.CodingSP.inconsistent_in_closed_signature,
    ``Classicism.Meta.CodingSP.inconsistent_of_permanent_licences,
    ``Classicism.Meta.CodingSP.pure_licence_of_finite,
    ``Classicism.Meta.CodingSP.permanent_licence,
    ``Classicism.Meta.CodingSP.guarded_permanent_licence,
    ``Classicism.Meta.CodingSP.guard_of_descriptors,
    ``Classicism.Meta.CodingSP.separation,
    ``Classicism.Proofs.ParamFreeSP.permanent_returns.derivable,
    ``Classicism.Meta.StrongPossibility.Coding.canonical_separation,
    ``Classicism.Meta.StrongPossibility.Coding.predecessors,
    ``Classicism.Meta.StrongPossibility.Coding.separation_of_coding,
    ``Classicism.Meta.StrongPossibility.Coding.coding_model,
    ``Classicism.Meta.StrongPossibility.Coding.psi_root,
    ``Classicism.Meta.StrongPossibility.Coding.phi_root,
    ``Classicism.Meta.StrongPossibility.Coding.code_iff,
    ``Classicism.Meta.StrongPossibility.Coding.fits_iff,
    ``Classicism.Meta.StrongPossibility.Coding.old_genuine,
    ``Classicism.Meta.StrongPossibility.Coding.old_eq_genuine,
    ``Classicism.Meta.StrongPossibility.Coding.seen_no_new,
    ``Classicism.Meta.StrongPossibility.Coding.whenNext_iff,
    ``Classicism.Meta.StrongPossibility.Coding.kinds_recorder,
    ``Classicism.Meta.StrongPossibility.Coding.kinds_anchor,
    ``Classicism.Meta.StrongPossibility.Coding.root_not_anchor,
    ``Classicism.Meta.StrongPossibility.Coding.root_not_recorder,
    ``Classicism.Meta.StrongPossibility.ParamFree.aw_decides,
    ``Classicism.Meta.StrongPossibility.Layers.isModel]
  let env ← getEnv
  for root in [``Classicism.Map.strong_possibility_r_inconsistent,
      ``Classicism.Map.strong_possibility_signature_r_inconsistent] do
    let seen := dependencies env [root] {}
    for required in shared do
      unless seen.contains required do
        throwError m!"{root} did not reach {required}"
    for n in seen.toList do
      if let some m := moduleOf env n then
        if unaryModule m then throwError m!"{root} reached {n} from the unary module {m}"
    for n in seen.toList do
      if let some m := moduleOf env n then
        if [`Classicism.StrongPossibility.ParameterFreeRecorders,
            `Classicism.StrongPossibility.ParameterFreeSeparation,
            `Classicism.StrongPossibility.ParameterFreeLicences].contains m then
          throwError m!"{root} reached {n} from the earlier parameter-free module {m}"
    for retired in [`Classicism.Meta.StrongPossibility.ParamFree.op,
        `Classicism.Meta.StrongPossibility.ParamFree.body,
        `Classicism.Meta.StrongPossibility.ParamFree.flag,
        `Classicism.Meta.StrongPossibility.ParamFree.code,
        `Classicism.Meta.StrongPossibility.ParamFree.source,
        `Classicism.Meta.StrongPossibility.ParamFree.recorder,
        `Classicism.Meta.StrongPossibility.ParamFree.SBody,
        `Classicism.Meta.StrongPossibility.ParamFree.holds_app_op,
        `Classicism.Meta.StrongPossibility.ParamFree.canonical_separation,
        `Classicism.Meta.ParamFreeSP.inconsistent_in_closed_signature,
        `Classicism.Meta.ProxyDiagonal.Q,
        `Classicism.Meta.ProxyDiagonal.canonical_proxy_separation,
        `Classicism.Meta.ProxyDiagonal.predecessors,
        `Classicism.Meta.ProxyDiagonal.pure_from_predecessors,
        `Classicism.Meta.ProxyDiagonal.inconsistent_in_admitted_signature,
        `Classicism.Meta.StrongPossibilityLicences.pure_inconsistent,
        `Classicism.Meta.UnarySP.inconsistent_in_closed_signature,
        `Classicism.Meta.StrongPossibility.UnaryCanonical.canonical_separation] do
      if seen.contains retired then throwError m!"{root} reached {retired}"
    logInfo m!"{root} uses the separation property of Q derived from the coding property of C and both pure permanence licences, and nothing from the earlier parameter-free term or the unary proof"

#print axioms Classicism.Map.strong_possibility_r_inconsistent
#print axioms Classicism.Map.strong_possibility_signature_r_inconsistent
