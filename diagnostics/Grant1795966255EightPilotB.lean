import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9753.EightPinPrice
def counts : Array Nat := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7]
def stars : Array Nat := #[11, 69, 98, 49, 88, 44, 22]
def weight (c i : Nat) : Nat :=
  let k := (stars[i]?.getD 0) &&& c
  counts[k]?.getD 0 + (if k = stars[i]?.getD 0 then 1 else 0)
def fee (r c : Nat) : Nat :=
  ((List.range 7).map fun i => if r.testBit i then weight c i else 0).sum
def small (r c : Nat) : Bool :=
  let n := counts[r]?.getD 0 + counts[c]?.getD 0
  decide (n ≤ 8 → fee r c ≤ n+2)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1600000 in
theorem one : (List.range 128).all (small 7) = true := by decide +kernel
end PEqualNP.Outside.L_meta_9753.EightPinPrice
