module

import Lean

open Lean

/- Traverse all project proof terms, including opaque theorem bodies.
We also collect the names of upstream modules used at the frontier,
but not their further dependencies. #print axioms checks those too. -/
meta def localDecl (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[idx.toNat]!
  return [`LSV,`Lane_Rigidity,`Lane_Product,`Lane_RateUI,`Lane_Identification,
    `Lane_Flux].any (fun p => p.isPrefixOf m)

set_option maxHeartbeats 12000000 in
run_cmd do
  -- Load private olean data throughout the graph to inspect opaque theorem bodies.
  let env ← Lean.importModules #[{ module := `LSV.MainTheorem }] {}
  let mut seen : NameSet := {}
  let mut imports : NameSet := {}
  let mut todo := #[`LSV.Statement.theorem1_1]
  for _ in [:1000000] do
    if todo.isEmpty then break
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "missing {n}"
    let mut arr := info.type.getUsedConstants
    if let some v := info.value? true then arr := arr ++ v.getUsedConstants
    for d in arr do
      if seen.contains d then continue
      if localDecl env d then todo := todo.push d
      else if let some idx := env.getModuleIdxFor? d then
        let m := env.header.moduleNames[idx.toNat]!
        if (`TauCeti).isPrefixOf m || (`PaperLib).isPrefixOf m then
          imports := imports.insert m
  unless todo.isEmpty do throwError "incomplete dependency walk"
  logInfo m!"Local declarations (including definitions and generated auxiliaries): {seen.toArray.size}"
  for n in (imports.toArray.qsort Name.lt) do logInfo m!"Upstream boundary: {n}"
  for n in [`LSV.BernsteinGrid.theorem1_1_of_unit,
      `LSV.BernsteinGrid.plan_martingales, `LSV.Glue.Policy.portion_mart,
      `LSV.BernsteinGrid.Plan.matches_all, `LSV.Young.meanlimit,
      `LSV.ProductMeasure.Spread.extract_pair, `LSV.Young.kernel_rigidity_4_1_geometric,
      `LSV.Band.Setting.collapse, `LSV.Identification.planned_fine,
      `LSV.Identification.gridToSquare, `LSV.Identification.nonempty_of_square] do
    if seen.contains n then logInfo m!"Verified path: {n}"
    else throwError "missing expected proof step: {n}"
  for n in [`LSV.Young.kernel_rigidity_4_1, `LSV.Young.Row.psd,
      `LSV.Rigidity.laplace_preserves_positivity] do
    if seen.contains n then throwError "unexpected alternative route: {n}"
