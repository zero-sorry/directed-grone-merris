import DirectedGroneMerris
import Lean
/-!
# DirectedGroneMerris axiom audit

Checks every theorem, definition, axiom and opaque declaration in every imported module under the
`DirectedGroneMerris` prefix (private declarations included) and fails if any of them depends on an
axiom other than the standard three: `propext`, `Classical.choice`, `Quot.sound`.
Both `sorry` (`sorryAx`) and `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`) are
rejected as axiom violations.

Run through `scripts/gate.sh`, which also imports every module file under `DirectedGroneMerris/`.
-/
open Lean Elab Command

/-- Standard Lean axioms permitted in verified proofs. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#directed_grone_merris_axiom_audit" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut mods : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]
    unless (`DirectedGroneMerris).isPrefixOf mod do continue
    mods := mods + 1
    let some data := env.header.moduleData[i]? | continue
    for c in data.constNames do
      -- skip compiler/elaborator auxiliaries, but NOT private user declarations
      if (privateToUserName c).isInternal then continue
      let some ci := env.find? c | continue
      let relevant : Bool := match ci with
        | ConstantInfo.thmInfo _ | ConstantInfo.defnInfo _
        | ConstantInfo.axiomInfo _ | ConstantInfo.opaqueInfo _ => true
        | _ => false
      unless relevant do continue
      checked := checked + 1
      if ci matches ConstantInfo.thmInfo _ then theorems := theorems + 1
      let axs ← collectAxioms c
      let extra := axs.filter (fun a => !allowedAxioms.contains a)
      unless extra.isEmpty do bad := bad.push (c, extra)
  logInfo m!"DirectedGroneMerris axiom audit: {mods} modules, {checked} declarations checked, \
    {bad.size} violations"
  logInfo m!"DirectedGroneMerris axiom audit: {theorems} of the checked declarations are theorems"
  if checked == 0 then
    throwError "DirectedGroneMerris axiom audit: no declarations found (wrong imports?)"
  for (c, extra) in bad do
    logError m!"AXIOM VIOLATION: {privateToUserName c} depends on disallowed axioms \
      {extra.toList.map privateToUserName}"

#directed_grone_merris_axiom_audit
