import Mathlib

open Lean Elab Command

namespace Choice805.Source
private def digit (n : Nat) : Nat :=
  if 65 ≤ n && n ≤ 90 then n-65 else
  if 97 ≤ n && n ≤ 122 then n-97+26 else
  if 48 ≤ n && n ≤ 57 then n-48+52 else
  if n=45 then 62 else 63

private def inflate (alphabet data : String) : Option String := Id.run do
  let mut table := (alphabet.toList.map String.singleton).toArray
  let bytes := data.toUTF8
  if bytes.size%3 != 0 then return none
  let mut previous := ""
  let mut pieces : List String := []
  for j in [:bytes.size/3] do
    let i := digit (bytes[3*j]!).toNat * 4096 + digit (bytes[3*j+1]!).toNat * 64 + digit (bytes[3*j+2]!).toNat
    if table.size < i then return none
    let value := if i = table.size then previous.push previous.toList.head! else table[i]!
    if value.isEmpty then return none
    if !previous.isEmpty then table := table.push (previous.push value.toList.head!)
    pieces := value :: pieces
    previous := value
  return some (String.join pieces.reverse)

elab "inflateProof " alphabet:str data:str : command => do
  let some src := inflate alphabet.getString data.getString | throwError "invalid proof encoding"
  let env ← getEnv
  match Parser.runParserCategory env `command src with
  | .error message => throwError "{message}"
  | .ok stx => elabCommand stx
end Choice805.Source

namespace Choice805.Test
inflateProof "\n ()01:=BFHP[]_abcdefhilmnoprstuvwxyz→" "AAdAATAAeAAOAAaAAbAAeAAWAAaAAZAABAAYAAPAAiAAKAATAAPAAcAAeAAQAA1AAeAAdAABAAFAAEAA_AA_AABAAWAAZAAAAAbAAcAAWAAgAAPAAeAATAABAAeAAVAATAAaAAcAATAAYAABAAUABDAAWABLAALABKABLAAcAAvAACAAiAABAAjAABAAkAABAAGAABAAIAAaAAaAAXAADAAAAABABuAABAACAAcAAaAAhABlAABAAiAAHAAeAAcAAfABMAAlABhAB4AB6AATAADABwAARABqAAfAAYAAvABmAAjAB_AB7AABAB9AAkAAHAAUAAPAAXAAmABsABvABwABGAATAAmAAZAAeAB1AB3AB5AB7ACCAACAAaABOAATAAcAB1ACPACfACBAB1AAJACSAAmABlAAHAABAAQAAjABtAABAAVAAPAAgABMAARAAVAAaACaACvAABAByAB0ACYACaAAeAC0AC2AC4AABAATAAiAARAAXAAfAASAATAASAC-ACEADMACHAABAC6AC8AATABEABuAAdAAWAAYAAbAABAAuAAXABiAAMACjABPAAcAANAABABKADIADKADMADOAASAC0ACEACbAAcAAPAASAAWAARAAsAAuAAA"
inflateProof "\n ():=BFTabehilmoprstu¬∧" "AAUAAMAALAAQAASAALAAPAABAAOAAJAAKAALAAOAAIAALAATAAUAABAACAAJAABAAKAABAAEAABAAGAAQAAQAAOAADAApAAKAAQAAYAAuAABAAJAAFAAUAASAAVAALAABAAXAAsAA9AA_AALAADAAAAABABKAApAAQAARAARAAQAATAANAAUABBAAvAAWAAqABFABAABCABEAA-ABAAADAA1AAvAAHAAJAAOAATABUAAFAABABNABPABRABTAAsAA4AAMAAA"
#check finitePattern
#check labelTest
end Choice805.Test
