import Mathlib
namespace PackedCut
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def fees : Array ℕ := #[2,4,6,8,10,12,18,24,32,64]
private def diffs : Array ℕ := #[3,3,3,3,3,3,3,3,5,3,5,3,5,3,5,3,7,3,5,5,5,5,5,5,9,3,5,7,5,5,7,5,11,3,5,7,7,5,7,7,13,3,5,7,9,5,7,7,19,3,5,7,9,11,7,7,25,3,5,7,9,11,13,7,33,3,5,7,9,11,13,15,65,3,5,7,9,11,13,15]

-- 12-bit lanes. Each lane stays below 2048 before a guard is added.
private def repeatWord (a : ℕ) : ℕ → ℕ
 | 0 => a
 | d+1 => let w := repeatWord a d
          w + (w <<< (12*2^d))
private def inputWord (j : ℕ) : ℕ → ℕ
 | 0 => 0
 | d+1 => if j=d then repeatWord 1 d <<< (12*2^d) else
          let w := inputWord j d
          w + (w <<< (12*2^d))
private def planes (d start : ℕ) := (List.range 16).toArray.map (fun i =>
  if i<d then inputWord i d else if start.testBit i then repeatWord 1 d else 0)
private def hits (cols : Array ℕ) (mask : ℕ) :=
  (List.range 16).foldl (fun a b => if mask.testBit b then a+cols[b]! else a) 0
private def guard (u x : ℕ) := (x &&& (u <<< 11)) >>> 11
private def atLeast (u x t : ℕ) := guard u (x+u*(2048-t))
private def histogram (u : ℕ) (cells : Array ℕ) :=
  (List.range 8).toArray.map (fun j => cells.foldl (fun s v => s+atLeast u v (j+1)) 0)
private def scores (h : Array ℕ) :=
  (List.range 10).toArray.map (fun f => (List.range 8).foldl
    (fun s j => s+diffs[8*f+j]!*h[j]!) 0)
private def allCost (u a : ℕ) (values : Array ℕ) (l : ℕ) :=
  (List.range 10).foldl (fun t f =>
    t ||| guard u (values[f]! + u*(2047-fees[f]!*l)-a)) 0
private def valid (d start r cap : ℕ) (masks widths : Array ℕ) : Bool :=
  let u := repeatWord 1 d
  let xs := planes d start
  let left := masks.map (hits xs)
  let right := (List.range 10).toArray.map (fun j => u*widths[j]!-left[j]!)
  let ls := scores (histogram u left)
  let rs := scores (histogram u right)
  let col := hits xs 65535
  let a := r*col
  let b := r*(16*u-col)
  (List.range (cap-1)).all (fun v =>
    (allCost u a ls (v+1) ||| allCost u b rs (cap-(v+1))) == u)
private def sigA : Array ℕ := #[22,41,42,21,204,3,240,3,16128,0]
private def widA : Array ℕ := #[3,3,3,3,4,2,4,2,6,0]
theorem one : valid 15 0 6 10 sigA widA=true := by decide +kernel
end PackedCut
