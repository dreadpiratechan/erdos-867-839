import Erdos867839v6

/-!
Axiom audit of EVERY declaration in ALL project modules (`Erdos.Proofs.*`).
Performs a single shared-state `Lean.CollectAxioms.collect` walk over all constants belonging to
the proof modules, asserting:
  * module count equals `expectedModules`,
  * no project module declares an `axiom`, and
  * every constant depends solely on `{propext, Classical.choice, Quot.sound}`.
Run from `lean-v6/`:  lake env lean verification/AxiomAudit.lean
-/

open Lean Elab Command

def expectedModules : Nat := 55

def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut mods : Array (Name × Nat) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Erdos.Proofs).isPrefixOf m then mods := mods.push (m, i)
  let mut names : Array Name := #[]
  let mut nThm := 0
  let mut axiomDecls : Array Name := #[]
  for (_, i) in mods do
    for ci in env.header.moduleData[i]!.constants do
      names := names.push ci.name
      if ci matches .axiomInfo _ then axiomDecls := axiomDecls.push ci.name
      if ci matches .thmInfo _ then nThm := nThm + 1
  logInfo m!"TOTAL: {names.size} constants ({nThm} theorems) in {mods.size} modules"
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  let usedList := st.axioms.toList.map toString
  logInfo m!"axioms used by any of them: {usedList}"
  logInfo m!"constants visited in the dependency walk (project and Mathlib): {st.visited.toList.length}"
  logInfo m!"axiom declarations inside the project modules: {axiomDecls.size}"
  let nonstandard := st.axioms.filter (fun a => !standardAxioms.contains a)
  if mods.size == expectedModules && nonstandard.isEmpty && axiomDecls.isEmpty then
    logInfo m!"AXIOM AUDIT PASSED: every constant of the {mods.size} modules depends only on propext, Classical.choice, Quot.sound"
  else
    if mods.size != expectedModules then
      logError m!"expected {expectedModules} project modules, found {mods.size}"
    for n in axiomDecls do
      logError m!"axiom declared in a project module: {n}"
    if !nonstandard.isEmpty then
      for n in names do
        let axs ← collectAxioms n
        if axs.any (fun a => !standardAxioms.contains a) then
          logError m!"non-standard axioms in {n}: {axs}"
    throwError "AXIOM AUDIT FAILED"
