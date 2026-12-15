import PPTGame
import Lean.Util.FoldConsts

/- Independent inspection of the constants in the kernel environment.
   This driver does not supply any lemma to the package. It starts at
   every constant of both modules and follows types and bodies directly,
   without using Lean's imported #print axioms summaries. -/

open Lean

set_option maxHeartbeats 400000000 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut roots : Array Name := #[]
  let mut todo : List Name := []
  let mods := env.header.moduleNames
  for target in [`BoundGame, `PPTGame] do
    let mut count := 0
    for i in [:mods.size] do
      if mods[i]! == target then
        let names := env.header.moduleData[i]!.constNames
        count := count + names.size
        roots := roots ++ names
    if count == 0 then throwError "Missing module {target}"
    logInfo m!"Module {target} has {count} constants"
  for n in roots do
    todo := n :: todo
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n | throwError "Missing declaration {n}"
    if info.isUnsafe then throwError "Unsafe dependency {n}"
    if let .axiomInfo _ := info then
      if !([ `propext, `Classical.choice, `Quot.sound ].contains n) then
        throwError "Unexpected axiom {n}"
      axs := axs.insert n
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  logInfo m!"Checked {roots.size} roots and a closure of {seen.toArray.size} constants"
  logInfo m!"Transitive axioms {axs.toArray.qsort Name.lt}"
  if axs.toArray.size != 3 then throwError "Review changed axiom list"

