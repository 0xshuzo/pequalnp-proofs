import PEqualNP.Defs
namespace PEqualNP.Outside.Grant1796056475Ports
def idle (x:Fin 9→Bool) := List.ofFn x ++ [false]
def oneZ : Fin 9→Bool := fun j => decide (j.val=4)
def hit : Fin 9→Bool := fun j => decide (j.val=0 ∨ j.val=4)
def on := List.ofFn oneZ ++ [true]
def lastRoute (S i:Nat) := if i<9 then i else S
def ground (x:Fin 9→Bool) := x 0 && (x 4 || x 8) || (x 1 && (x 5 || x 8)) ||
     (x 2 && (x 6 || x 8)) || (x 3 && (x 7 || x 8))

end PEqualNP.Outside.Grant1796056475Ports

namespace PEqualNP.Outside.Grant1796056475Ports
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.HeptadCover
def rawIndex (p : Fin 13) : Fin 26 := Fin.castAdd 13 p
def lineIndex (l : Fin 13) : Fin 26 := Fin.natAdd 13 l
def active (p l:Fin 13) (x:Fin 26→Bool) : Prop :=
  p∈singerLines3 l ∧ x (rawIndex p)=true ∧ x (lineIndex l)=true
instance (p l:Fin 13) (x:Fin 26→Bool) : Decidable (active p l x) := by unfold active;infer_instance
def whole (x:Fin 26→Bool) := decide (∃ p l,active p l x)
def outside (x:Fin 26→Bool) := decide (∃ p l,p∉singerLines3 0 ∧ l≠0 ∧ active p l x)
def part (p:Fin 13) (x:Fin 26→Bool) := decide (∃ l:Fin 13, l≠0 ∧ p∈singerLines3 l ∧ x (lineIndex l)=true)
def features (x:Fin 26→Bool) : List Bool :=
 [x 0,x 1,x 3,x 9,part 0 x,part 1 x,part 3 x,part 9 x,x 13,outside x]
def planeInput (a:Fin 9→Bool) (extra:Bool) : Fin 26→Bool :=
  fun j=> match j.val with
  | 0 => a 0 | 1 => a 1 | 3 => a 2 | 9 => a 3
  | 17 => a 4 | 14 => a 5 | 16 => a 6 | 22 => a 7 | 13 => a 8
  | 4 => extra | _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem idleSamples : ∀ a:Fin 9→Bool,
    features (planeInput a false)=idle a ∧ whole (planeInput a false)=ground a := by decide +kernel
set_option maxRecDepth 16000 in
theorem liveSample : features (planeInput oneZ true)=on ∧ whole (planeInput oneZ true)=true := by decide +kernel
end PEqualNP.Outside.Grant1796056475Ports
