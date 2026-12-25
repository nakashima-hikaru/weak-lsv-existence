module

import Lean

open Lean

/-- Check exactly which local declarations occur in the proof term.
Only declarations introduced by Lane_Rigidity need traversing: no
upstream mathlib declaration can refer to a downstream LSV lemma. -/
meta def deps (env : Environment) (c : Name) : Array Name := Id.run do
  let some info := env.checked.get.find? c | return #[]
  let mut arr := info.type.getUsedConstants
  if let some v := info.value? true then arr := arr ++ v.getUsedConstants
  return arr.filter fun n => match env.getModuleIdxFor? n with
    | none => Name.isPrefixOf `LSV n
    | some idx => Name.isPrefixOf `Lane_Rigidity env.header.moduleNames[idx.toNat]!

run_cmd do
  -- Load private olean data throughout the graph to inspect opaque theorem bodies.
  let env ← Lean.importModules #[{ module := `Lane_Rigidity.BandRigidity }] {}
  let mut seen : NameSet := {}
  let mut todo := #[`LSV.Young.kernel_rigidity_4_1_geometric]
  for _ in [:65536] do
    if todo.isEmpty then break
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    todo := todo ++ deps env n
  unless todo.isEmpty do throwError "dependency trace incomplete"
  for n in [`LSV.Young.kernel_rigidity_4_1, `LSV.Young.Row.psd, `LSV.Young.Row.dirac,
      `LSV.Young.rigidity_4_1, `LSV.Rigidity.collapse, `LSV.Rigidity.laplace_preserves_positivity] do
    if seen.contains n then throwError "old proof crossed: {n}"
  for n in [`LSV.Young.extract_pair, `LSV.Young.OneSided.pair_rows, `LSV.Band.extend,
      `LSV.Band.Setting.geometric, `LSV.Band.Setting.lower, `LSV.Band.box_equality,
      `LSV.Band.Setting.collapse, `LSV.Young.Row.band_dirac] do
    unless seen.contains n do throwError "missing step: {n}"
  for n in (seen.toArray.qsort Name.lt) do logInfo m!"{n}"
