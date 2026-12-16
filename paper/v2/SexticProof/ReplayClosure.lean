import Lean.Replay

/-!
# Replaying the two main statements from an empty environment

For Lean 4.19.0. After `lake build`, run the following commands from the
package directory with this script next to the source files.

```sh
lake env lean --trust=0 -o .lake/build/lib/lean/FullStatement.olean FullStatement.lean
lake env lean --trust=0 -s32768 --run ReplayClosure.lean
```

Read the compiled libraries and project in one environment. In a second
environment, initially empty, send the dependencies of the two named
theorems to Lean's own kernel, including external definitions and
proofs. Permit only three axioms from Lean's Init modules. The kernel
generates the quotient primitives. This procedure assumes a trusted
Lean installation, native execution environment and well-formed input
files. It uses the same kernel as the ordinary build.
-/

open Lean

private abbrev Batch := Std.HashMap Name ConstantInfo

private def collect (src : Environment) (targets : List Name) : IO Batch := do
  let mut needed : Batch := {}
  let mut todo := targets
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while !todo.isEmpty do
    let n :: rest := todo | unreachable!
    todo := rest
    if needed.contains n then continue
    let some c := src.find? n | throw <| IO.userError s!"Missing {n} in source"
    if c.isUnsafe || c.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {n}"
    if c.isAxiom then
      let some idx := src.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}"
      unless allowed.contains n && (`Init).isPrefixOf src.header.moduleNames[idx]! do
        throw <| IO.userError s!"Unexpected axiom {n}"
    needed := needed.insert n c
    for d in c.getUsedConstantsAsSet do
      if !needed.contains d then todo := d :: todo
    if let .inductInfo i := c then
      todo := i.all ++ i.ctors ++ todo
  return needed

/-- Classify the compiler entries omitted by the replay of the project
and check that no safe project declaration uses any of them. -/
private def checkOmissions (src : Environment) : IO Unit := do
  let mut omitted : NameSet := {}
  let mut used : NameSet := {}
  let mut stages := 0
  let mut stubs := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    if !(`Sextic).isPrefixOf m then continue
    for c in data.constants do
      if c.isPartial then throw <| IO.userError s!"Partial declaration {c.name}"
      if c.isUnsafe then
        omitted := omitted.insert c.name
        let .str _ suffix := c.name | throw <| IO.userError s!"Unexpected name {c.name}"
        if c.isDefinition && (suffix == "_cstage1" || suffix == "_cstage2") then
          stages := stages + 1
        else if c.isAxiom && (suffix.startsWith "_elambda_" || suffix.startsWith "_spec_") then
          let some body := src.find? (.str c.name "_cstage2") |
            throw <| IO.userError s!"Missing compiler-stage definition for {c.name}"
          unless body.isDefinition && body.isUnsafe do
            throw <| IO.userError s!"Unexpected compiler-stage entry for {c.name}"
          stubs := stubs + 1
        else
          throw <| IO.userError s!"Unexpected unsafe entry {c.name}"
      else
        for n in c.getUsedConstantsAsSet do
          used := used.insert n
  for n in omitted do
    if used.contains n then throw <| IO.userError s!"Reference to omitted declaration {n}"
  IO.println s!"The {stages + stubs} unsafe project entries comprise {stages} compiler-stage definitions and {stubs} compiler stubs."
  IO.println "No safe project declaration references these entries. No partial project entries."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `FullStatement }] {} (trustLevel := 0)
  let targets := [`Sextic.theorem_1_1, `nested_trajectories]
  for t in targets do
    unless (src.find? t).any (·.isTheorem) do throw <| IO.userError s!"Missing theorem {t}"
  checkOmissions src
  -- Nat and Eq are used by numeral reduction and the quotient primitives.
  let foundations ← collect src [`Nat, `Eq]
  let empty ← mkEmptyEnvironment 0
  unless empty.constants.toList.isEmpty do throw <| IO.userError "Expected empty environment"
  let seed ← empty.replay foundations
  let .ok qseed := seed.addDeclCore 0 .quotDecl (cancelTk? := none)
    | throw <| IO.userError "Could not generate quotient primitives"
  let needed ← collect src (targets ++ [`Nat, `Eq])
  IO.println s!"Reconstructing {needed.size} declarations from an empty environment."
  (← IO.getStdout).flush
  let mut checked := Environment.ofKernelEnv qseed.toKernelEnv
  let mut modules := 0
  let mut project := 0
  let mut thms := 0
  let mut axioms : NameSet := {}
  for m in src.header.moduleNames, data in src.header.moduleData do
    let mut batch : Batch := {}
    for entry in data.constants do
      let some c := needed[entry.name]? | continue
      if (checked.find? c.name).isSome then continue
      batch := batch.insert c.name c
      if (`Sextic).isPrefixOf m || m == `FullStatement then project := project + 1
      if c.isTheorem then thms := thms + 1
      if c.isAxiom then axioms := axioms.insert c.name
    if batch.isEmpty then continue
    try
      let next ← checked.replay batch
      checked := Environment.ofKernelEnv next.toKernelEnv
    catch err =>
      throw <| IO.userError s!"Kernel replay failed in {m}: {err}"
    modules := modules + 1
    if modules % 200 == 0 then
      IO.println s!"{modules} modules checked through {m}"
      (← IO.getStdout).flush
  for (n,c) in needed.toList do
    let some result := checked.find? n | throw <| IO.userError s!"Missing {n} after replay"
    unless result.type == c.type && result.levelParams == c.levelParams &&
        result.isTheorem == c.isTheorem && result.value? true == c.value? true do
      throw <| IO.userError s!"Mismatched {n} after replay"
  IO.println s!"Rechecked {targets} with Lean's kernel at trust level zero."
  IO.println s!"Reconstructed {needed.size} declarations, including {thms} theorems."
  IO.println s!"Originating in the project and FullStatement.lean: {project}. External: {needed.size - project}."
  IO.println s!"Axioms: {axioms.toList}. No external modules imported into the checking environment."
