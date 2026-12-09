import Mathlib
namespace CutCalc
set_option maxHeartbeats 0
set_option maxRecDepth 5000
private def fees : Array ℕ := #[2,4,6,8,10,12,18,24,32,64]
private def table : Array ℕ := #[0,3,6,9,12,15,18,21,24,0,5,8,13,16,21,24,29,32,0,7,10,15,20,25,30,35,40,0,9,12,17,24,29,34,41,46,0,11,14,19,26,33,38,45,52,0,13,16,21,28,37,42,49,56,0,19,22,27,34,43,54,61,68,0,25,28,33,40,49,60,73,80,0,33,36,41,48,57,68,81,96,0,65,68,73,80,89,100,113,128]
private def pc : Array ℕ := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8]

private def pop (s : ℕ) : ℕ := pc[s%256]! + pc[s/256]!
private def feeLower (d a : ℕ) (v : Array ℕ) (f : ℕ) : ℕ :=
  let off := 9*f
  let t := table[off+v[0]!]! + table[off+v[1]!]! + table[off+v[2]!]! +
      table[off+v[3]!]! + table[off+v[4]!]! + table[off+v[5]!]! +
      table[off+v[6]!]! + table[off+v[7]!]! + table[off+v[8]!]! + table[off+v[9]!]!
  max d ((t+fees[f]!-1-a)/fees[f]!)
private def price (a : ℕ) (v : Array ℕ) :=
  (List.range 10).foldl (fun d f => feeLower d a v f) 1
private def panel (r : ℕ) (sig : Array ℕ) (s : ℕ) :=
  let v := sig.map (fun h => pop (h &&& s))
  price (r*pop s) v
private def valid (r cap : ℕ) (sig : Array ℕ) (s : ℕ) :=
  cap < panel r sig s + panel r sig (65535-s)
private def scan (r cap : ℕ) (sig : Array ℕ) (base : ℕ) : ℕ → Bool
  | 0 => decide (valid r cap sig base)
  | b+1 => scan r cap sig base b && scan r cap sig (base+2^b) b
private def sigA : Array ℕ := #[22,41,42,21,204,3,240,3,16128,0]
theorem calibration : scan 6 10 sigA 0 8 = true := by decide +kernel
end CutCalc
