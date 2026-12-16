module

public import Lean

public section

/-! Run after building Challenge and Solution. Compare the theorem types
and the local definitions they use in two separate environments. Lean's
expression equality allows renaming bound variables. This script uses the
installed Mathlib dependencies and Lean's own axiom collector. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := [`Sextic.Palomar.sextic, `Sextic.Palomar.isolated_trajectories,
    `Sextic.Palomar.nested_trajectories, `Sextic.Palomar.count_error]
  let defs := [`Hilbert16.Plane, `Hilbert16.Field, `Hilbert16.velocity, `Hilbert16.DegreeLE,
    `Hilbert16.Solves, `Hilbert16.PeriodicOrbit, `Hilbert16.LimitCycle, `Hilbert16.limitCycles,
    `Hilbert16.hilbertNumber]
  let chal ← importModules #[{ module := `Challenge }] {} (trustLevel := 0)
  let sol ← importModules #[{ module := `Solution }] {} (trustLevel := 0)
  if sol.header.moduleNames.contains `Challenge then
    throw <| IO.userError "Solution imports Challenge."
  for name in chal.header.moduleNames do
    if (`Sextic).isPrefixOf name || name == `Solution || name == `Statement ||
        name == `FullStatement then
      throw <| IO.userError s!"Challenge imports the proof module {name}."
  for n in targets ++ defs do
    let some c := chal.find? n | throw <| IO.userError s!"Missing {n} in Challenge."
    let some s := sol.find? n | throw <| IO.userError s!"Missing {n} in Solution."
    if c.type != s.type || c.levelParams != s.levelParams then
      throw <| IO.userError s!"Type mismatch for {n}."
    if targets.contains n then
      unless s.isTheorem && c.isTheorem do
        throw <| IO.userError s!"Expected a theorem {n}."
    else if c.value?.isNone || c.value? != s.value? then
      throw <| IO.userError s!"Definition mismatch for {n}."
  IO.println s!"Checked {targets.length} theorem types and {defs.length} definitions."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in targets do
    let (axioms, _) ← (collectAxioms name : CoreM _).toIO
      { fileName := "Compare.lean", fileMap := FileMap.ofString "" } { env := sol }
    for ax in axioms do
      unless allowed.contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {name}."
    IO.println s!"'{name}' depends on axioms: {axioms.toList}"
