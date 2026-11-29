import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.FivePorts
structure Site where
  id : Nat
  mask : Nat
  pat : Nat
  rawPos : Nat
  rawNeg : Nat
deriving DecidableEq
def bank : List Site := [
  ⟨44,833536,557056,0,557056⟩,
  ⟨16,522,514,0,514⟩,
  ⟨19,544,544,0,544⟩,
  ⟨13,592145,65792,0,65792⟩,
  ⟨41,917632,524416,0,524416⟩,
  ⟨24,401408,139264,0,139264⟩,
  ⟨21,131104,131104,0,131104⟩,
  ⟨18,393219,131074,0,131074⟩,
  ⟨32,21508,17408,0,17408⟩,
  ⟨23,394752,131584,0,131584⟩,
  ⟨30,17492,16448,0,16448⟩,
  ⟨20,8226,8224,0,8224⟩,
  ⟨22,9728,8704,0,8704⟩,
  ⟨12,70913,4352,0,4352⟩,
  ⟨40,34944,32896,0,32896⟩,
  ⟨0,15,0,15,0⟩,
  ⟨15,46,34,0,34⟩,
  ⟨29,1088,1088,0,1088⟩,
  ⟨38,526344,524296,0,524296⟩,
  ⟨37,32776,32776,0,32776⟩,
  ⟨1,240,0,240,0⟩,
  ⟨35,120,8,0,136⟩,
  ⟨25,262235,64,0,68⟩,
  ⟨28,262148,262148,0,262148⟩,
  ⟨34,282624,278528,0,278528⟩,
  ⟨31,262208,262208,0,262208⟩,
  ⟨3,61440,0,61440,0⟩,
  ⟨27,16388,16388,0,16388⟩,
  ⟨4,983040,0,983040,0⟩,
  ⟨2,3840,0,3840,0⟩,
  ⟨26,17412,1028,0,1028⟩,
  ⟨17,8194,8194,0,8194⟩,
  ⟨33,263168,263168,0,263168⟩,
  ⟨42,34816,34816,0,34816⟩,
  ⟨39,2176,2176,0,2176⟩,
  ⟨36,2056,2056,0,2056⟩,
  ⟨43,952072,524288,0,526336⟩,
  ⟨5,69888,0,0,17⟩,
  ⟨14,17,0,0,69632⟩]
def pos (s:Site) (v:Nat) : Bool := s.mask.testBit v && !(s.pat.testBit v)
def neg (s:Site) (v:Nat) : Bool := s.pat.testBit v
def falseOn (s:Site) (x:Nat) : Bool := (x &&& s.mask) == s.pat
def needLit (g v:Nat) : Bool :=
  (bank.any (fun s => s.id == g && !(s.rawPos.testBit v) &&
    (pos s v || (s.rawNeg.testBit v && !(neg s v))))) &&
  ((bank.filter (fun s=> s.id != g && pos s v)).map Site.id == [3])
def needBoard (g x:Nat) : Bool :=
  (bank.any (fun s=> s.id == g && falseOn s x &&
    (((x &&& s.rawPos) != 0) || ((x &&& s.rawNeg) != s.rawNeg)))) &&
  ((bank.filter (fun s=> s.id != g && falseOn s x)).map Site.id == [3])
theorem data : (needLit 44 13 && needLit 26 14 && needLit 43 15 &&
     needBoard 5 132120 && needBoard 14 66120) = true := by decide
def destinations : Finset Nat := {44,26,43,5,14}
theorem five : destinations.card=5 := by decide
theorem capacity (first extra:Finset Nat) (a:first.card≤2) (b:extra.card≤2)
    (needs:destinations ⊆ first∪extra) : False := by
  have h := Finset.card_le_card needs
  have g := Finset.card_union_le first extra
  have f := five
  omega
end PEqualNP.Outside.L_pcx_166.FivePorts
