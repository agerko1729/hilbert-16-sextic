module

public import Lean

public section

/-! Run after building Challenge and Solution. Compare the theorem types
in separate environments. Follow their references through the types and
values of local definitions and auxiliary theorems, including generated
proofs of typeclass instances. Skip the four target proof bodies in the
comparison and check the Solution axioms separately. Lean's expression
equality allows renaming bound variables. Shared external modules are trusted. -/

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
  let mut todo := targets ++ defs
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := chal.find? n | throw <| IO.userError s!"Missing {n} in Challenge."
    let some s := sol.find? n | throw <| IO.userError s!"Missing {n} in Solution."
    let some ci := chal.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}."
    let some si := sol.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}."
    if chal.header.moduleNames[ci]! != `Challenge then
      if targets.contains n || defs.contains n ||
          chal.header.moduleNames[ci]! != sol.header.moduleNames[si]! then
        throw <| IO.userError s!"Unexpected origin for {n}."
      continue
    if c.type != s.type || c.levelParams != s.levelParams then
      throw <| IO.userError s!"Type mismatch for {n}."
    if targets.contains n then
      unless s.isTheorem && c.isTheorem do
        throw <| IO.userError s!"Expected a theorem {n}."
      todo := c.type.getUsedConstants.toList ++ todo
    else
      unless (s.isDefinition && c.isDefinition) ||
          (s.isTheorem && c.isTheorem && !defs.contains n) do
        throw <| IO.userError s!"Unexpected declaration kind for {n}."
      if c.value? (allowOpaque := true) != s.value? (allowOpaque := true) then
        throw <| IO.userError s!"Value mismatch for {n}."
      if !defs.contains n then
        IO.println s!"Checked auxiliary declaration {n}."
      todo := c.getUsedConstantsAsSet.toList ++ todo
  IO.println s!"Checked {targets.length} theorem types and {defs.length} definitions."
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in targets do
    let (axioms, _) ← (collectAxioms name : CoreM _).toIO
      { fileName := "Compare.lean", fileMap := FileMap.ofString "" } { env := sol }
    for ax in axioms do
      unless allowed.contains ax do
        throw <| IO.userError s!"Unexpected axiom {ax} in {name}."
    IO.println s!"'{name}' depends on axioms: {axioms.toList}"
