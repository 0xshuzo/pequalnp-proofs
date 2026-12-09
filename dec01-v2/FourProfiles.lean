import Mathlib

namespace MatchingRectangleFloor.FourProfiles
abbrev Image := Fin 4
abbrev Profile := Fin 21
def maskA : Profile → ℕ := ![3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 6, 6, 6, 6, 9, 9, 9, 10, 10, 12]
def maskB : Profile → ℕ := ![3, 5, 6, 9, 10, 12, 5, 6, 9, 10, 12, 6, 9, 10, 12, 9, 10, 12, 10, 12, 12]
def row : Profile → ℕ := ![0, 0, 0, 0, 0, 32, 0, 0, 0, 512, 0, 0, 4096, 0, 0, 0, 0, 0, 0, 0, 0]
def need (i : Profile) (v w : Image) : Bool :=
  decide (w ≠ v) &&
    (!((maskA i).testBit w.val) || (maskA i).testBit v.val) &&
    (!((maskB i).testBit w.val) || (maskB i).testBit v.val)
def compatible (i j : Profile) : Bool := (row i).testBit j.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem fits (i j : Profile) :
    compatible i j = true ↔
      ∀ v w z : Image, need i v w = true → need j v z = true → w = z := by
  exact (by decide : ∀ a b : Profile, compatible a b = true ↔
        ∀ v w z : Image, need a v w = true → need b v z = true → w=z) i j

def sameSplit (a b c d : Profile) : Bool :=
  decide (a=b ∧ b=c ∧ c=d ∧ maskA a + maskB a=15 ∧
    (maskA a &&& maskB a)=0)

/-- Passing all six necessary pair tests forces all outputs to use the same partition. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem four :
    ∀ a b : Profile, compatible a b=true →
      ∀ c : Profile, compatible a c=true → compatible b c=true →
        ∀ d : Profile, compatible a d=true → compatible b d=true → compatible c d=true →
          sameSplit a b c d=true := by decide

/-- Every two-element support on four images is represented by one of the six masks. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem cover (s t : Finset Image) (hs : s.card=2) (ht : t.card=2) :
    ∃ i : Profile, (∀ j : Image, (maskA i).testBit j.val=decide (j∈s)) ∧
                   (∀ j : Image, (maskB i).testBit j.val=decide (j∈t)) ∨
      (∀ j : Image, (maskA i).testBit j.val=decide (j∈t)) ∧
      (∀ j : Image, (maskB i).testBit j.val=decide (j∈s)) := by
  exact (by decide : ∀ s t : Finset Image, s.card=2 → t.card=2 →
    ∃ i : Profile, (∀ j : Image, (maskA i).testBit j.val=decide (j∈s)) ∧
                   (∀ j : Image, (maskB i).testBit j.val=decide (j∈t)) ∨
      (∀ j : Image, (maskA i).testBit j.val=decide (j∈t)) ∧
      (∀ j : Image, (maskB i).testBit j.val=decide (j∈s))) s t hs ht

end MatchingRectangleFloor.FourProfiles
