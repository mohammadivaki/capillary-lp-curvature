import CapillaryCurvature

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `CapillaryCurvature`, including
private declarations. The dependency checks below are separate from the axiom audit.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CapillaryCurvature.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CapillaryCurvature
  for path in (← System.FilePath.walkDir "CapillaryCurvature") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CapillaryCurvature).isPrefixOf m

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => isProjectModule env.header.moduleNames[i.toNat]!

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

/- Follow project dependencies through types and proof terms. Stop at library imports. -/
private partial def dependencies (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  for d in ci.getUsedConstantsAsSet do
    result := dependencies env d result
  return result

/- Trace bodies separately. A theorem mentioned only in the type of another
declaration does not count as a proof of an intermediate step. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def proofPaths : List (Name × List Name) := [
  (`CapillaryCurvature.theorem_1_1, [
    `CapillaryCurvature.DataOnCap.extend,
    `CapillaryCurvature.Solution.surface,
    `CapillaryCurvature.curvature_in_chart,
    `CapillaryCurvature.exists_solution,
    `CapillaryCurvature.Continuation.solve_with_estimates,
    `CapillaryCurvature.Continuation.margin_exists,
    `CapillaryCurvature.path_support_bounds,
    `CapillaryCurvature.apriori_support,
    `CapillaryCurvature.lemma_3_2,
    `CapillaryCurvature.Interior.interior_bound,
    `CapillaryCurvature.Interior.Ortho.second,
    `CapillaryCurvature.Interior.Ortho.dtau_eq,
    `CapillaryCurvature.Interior.Conditions.column_cauchy,
    `CapillaryCurvature.lemma_3_1_uniform,
    `CapillaryCurvature.boundary_exclusion,
    `CapillaryCurvature.Interior.absorption,
    `CapillaryCurvature.model_upper_trace,
    `CapillaryCurvature.Quotient.interior,
    `CapillaryCurvature.Quotient.boundary,
    `CapillaryCurvature.QuotientEK.support,
    `CapillaryCurvature.QuotientEK.uniform_estimate,
    `CapillaryCurvature.Continuation.uniform_higher,
    `CapillaryCurvature.Continuation.higher_fixed_of_exponent,
    `CapillaryCurvature.smooth_representative,
    `CapillaryCurvature.model_unique,
    `CapillaryCurvature.Start.System.initial_iso,
    `CapillaryCurvature.Continuation.Quotient.reduction,
    `CapillaryCurvature.Continuation.Quotient.shifted,
    `CapillaryCurvature.Continuation.Family.degree_nonzero,
    `CapillaryCurvature.Continuation.Family.solve]),
  (`CapillaryCurvature.lemma_3_1_cap, [
    `CapillaryCurvature.lemma_3_1_general,
    `CapillaryCurvature.Spherical.cap,
    `CapillaryCurvature.Spherical.eval,
    `CapillaryCurvature.support_gradSq]),
  (`CapillaryCurvature.theorem_3_3_cap, [
    `CapillaryCurvature.theorem_3_3,
    `CapillaryCurvature.Spherical.cap]),
  (`CapillaryCurvature.lemma_3_1_general, [
    `CapillaryCurvature.GeneralSolution.linearized,
    `CapillaryCurvature.boundary_exclusion,
    `CapillaryCurvature.Interior.absorption]),
  (`CapillaryCurvature.lemma_3_2_all_angles, [
    `CapillaryCurvature.BasePlane.gradient_comparison,
    `CapillaryCurvature.BasePlane.cap_support_eq,
    `CapillaryCurvature.BasePlane.base_gradient_eq]),
  (`CapillaryCurvature.theorem_3_3, [
    `CapillaryCurvature.lemma_3_1_uniform,
    `CapillaryCurvature.Radii.linearized,
    `CapillaryCurvature.lemma_3_2,
    `CapillaryCurvature.bounds_of_gradient])]

run_cmd do
  let env ← getEnv
  for (target, paths) in proofPaths do
    let proof := proofTerms env target
    for intermediate in paths do
      unless proof.contains intermediate do
        throwError "Missing proof dependency {intermediate} in {target}"
    logInfo m!"Checked {paths.length} proof dependencies of {target}."
  let all := dependencies env `CapillaryCurvature.theorem_1_1
  for step in [`CapillaryLp.LLN.Homotopy.initial_index, `CapillaryLp.LLN.Homotopy.exists_zero] do
    unless all.contains step do
      throwError "Missing degree argument {step}"

#print axioms CapillaryCurvature.theorem_1_1
#print axioms CapillaryCurvature.lemma_3_1_general
#print axioms CapillaryCurvature.lemma_3_1
#print axioms CapillaryCurvature.lemma_3_2
#print axioms CapillaryCurvature.lemma_3_2_all_angles
#print axioms CapillaryCurvature.theorem_3_3
#print axioms CapillaryCurvature.lemma_3_1_cap
#print axioms CapillaryCurvature.theorem_3_3_cap
