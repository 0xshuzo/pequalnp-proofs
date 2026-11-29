import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.RawPairData
def board : Array Nat := #[131233, 262466, 524934, 1293, 2584, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 274945, 549888, 51203, 102404, 204810, 409620, 819240]
def thin (n : Nat) : Bool := n &&& (n-1) == 0
def remove (D : List (Nat × Nat)) (r : Nat) : Nat :=
  D.foldl (fun w i => if r=i.1 then w ||| (1 <<< i.2) else w) 0
def retained (D : List (Nat × Nat)) : Array Nat :=
  (List.range 20).toArray.map fun r => (board[r]!) ^^^ ((board[r]!) &&& remove D r)
def test (a b : Nat) (D : List (Nat × Nat)) : Bool :=
  let h := (1 <<< a) ||| (1 <<< b)
  let left := retained D
  decide (D.length ≤ 4) && (List.range 20).all fun r =>
    (List.range r).all fun s =>
      thin (left[r]! &&& ((board[s]!) ||| h)) || thin (left[s]! &&& ((board[r]!) ||| h))
def deck0_1 : List (Nat × Nat) := [(3,0),(13,0),(0,0)]
theorem pass0_1 : test 0 1 deck0_1 = true := by decide
end PEqualNP.Outside.L_meta_9838.RawPairData
