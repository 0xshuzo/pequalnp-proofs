import Mathlib
import PEqualNP.Defs
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let text := "let block := fun i : Nat => if i < 2 then 0 else i-1\nlet terms := (List.range 4).flatMap fun i =>\n  ((List.range 8).filter fun z => block (z/2) != block i).map fun z => (i,z)\nlet edge := fun a b c d : Nat => (a=c ∧ b=d) ∨ (a=d ∧ b=c)\nlet common := fun (i z j w : Nat) =>\n  let shared := fun a => edge a z (2*j) w ∨ edge a z (2*j+1) w\n  (if shared (2*i) then 1 else 0) + (if shared (2*i+1) then 1 else 0)\nlet pairs := (terms.flatMap fun t => terms.map fun u => (t,u)).filter fun (t,u) =>\n  common t.1 t.2 u.1 u.2 == 1\npairs.countP (fun (t,u) => (t.1 < 2) == (u.1 < 2)) = 8 ∧\n  pairs.countP (fun (t,u) => (t.1 < 2) != (u.1 < 2)) = 32"
  match Parser.runParserCategory env `term text "<recorded statement>" with
  | .error e => throwError "Recorded term parse failed: {e}"
  | .ok _ => logInfo "Parsed the exact original catalog term"

set_option autoImplicit false
theorem PEqualNPChecker.recorded :
(
let block := fun i : Nat => if i < 2 then 0 else i-1
let terms := (List.range 4).flatMap fun i =>
  ((List.range 8).filter fun z => block (z/2) != block i).map fun z => (i,z)
let edge := fun a b c d : Nat => (a=c ∧ b=d) ∨ (a=d ∧ b=c)
let common := fun (i z j w : Nat) =>
  let shared := fun a => edge a z (2*j) w ∨ edge a z (2*j+1) w
  (if shared (2*i) then 1 else 0) + (if shared (2*i+1) then 1 else 0)
let pairs := (terms.flatMap fun t => terms.map fun u => (t,u)).filter fun (t,u) =>
  common t.1 t.2 u.1 u.2 == 1
pairs.countP (fun (t,u) => (t.1 < 2) == (u.1 < 2)) = 8 ∧
  pairs.countP (fun (t,u) => (t.1 < 2) != (u.1 < 2)) = 32
) := by
  decide +kernel

#print axioms PEqualNPChecker.recorded

run_cmd do
  let env ← getEnv
  let some ci := env.find? `PEqualNPChecker.recorded | throwError "missing recorded type"
  let refs := ci.type.getUsedConstantsAsSet.toList
  logInfo m!"Recorded type constants: {refs}"
  for n in refs do
    if (`PEqualNPChecker).isPrefixOf n then
      throwError "Recorded type depends on its own auxiliary declaration: {n}"
