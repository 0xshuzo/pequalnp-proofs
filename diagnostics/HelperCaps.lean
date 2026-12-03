import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace Eleven19222
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
abbrev I := BitVec 4
abbrev W := BitVec 8
abbrev N := BitVec 5
def pop (x : I) : N := (if x.getLsbD 0 then 1 else 0) + (if x.getLsbD 1 then 1 else 0) + (if x.getLsbD 2 then 1 else 0) + (if x.getLsbD 3 then 1 else 0)
def clean (a b : I) : Bool := (a == 0) || (b == 0) || ((a == b) && (pop a == 1))
theorem placement (a b c d e f g h : I) (h0 : clean a e = true) (h1 : clean b f = true) (h2 : clean c g = true) (h3 : clean d h = true)
    (ord : (pop e+pop f+pop g+pop h) ≤ (pop a+pop b+pop c+pop d)) (lb : 6 ≤ (pop e+pop f+pop g+pop h)) :
    (pop a+pop b+pop c+pop d) ≤ 8 ∧ ((pop e+pop f+pop g+pop h) = 6 → (((pop a = 4) ∨ (pop b = 4) ∨ (pop c = 4) ∨ (pop d = 4)) ∨ ((3 ≤ pop a ∧ 3 ≤ pop b) ∨ (3 ≤ pop a ∧ 3 ≤ pop c) ∨ (3 ≤ pop a ∧ 3 ≤ pop d) ∨ (3 ≤ pop b ∧ 3 ≤ pop c) ∨ (3 ≤ pop b ∧ 3 ≤ pop d) ∨ (3 ≤ pop c ∧ 3 ≤ pop d)))) ∧ ((pop e+pop f+pop g+pop h) = 7 → ((pop a = 4) ∨ (pop b = 4) ∨ (pop c = 4) ∨ (pop d = 4)) ∧ ((3 ≤ pop a ∧ 3 ≤ pop b) ∨ (3 ≤ pop a ∧ 3 ≤ pop c) ∨ (3 ≤ pop a ∧ 3 ≤ pop d) ∨ (3 ≤ pop b ∧ 3 ≤ pop c) ∨ (3 ≤ pop b ∧ 3 ≤ pop d) ∨ (3 ≤ pop c ∧ 3 ≤ pop d))) ∧ ((pop e+pop f+pop g+pop h) = 8 → ((4 ≤ pop a ∧ 4 ≤ pop b) ∨ (4 ≤ pop a ∧ 4 ≤ pop c) ∨ (4 ≤ pop a ∧ 4 ≤ pop d) ∨ (4 ≤ pop b ∧ 4 ≤ pop c) ∨ (4 ≤ pop b ∧ 4 ≤ pop d) ∨ (4 ≤ pop c ∧ 4 ≤ pop d))) := by
  unfold clean pop at *
  bv_decide
theorem tiny (a b c d e f g h : I) (h0 : clean a e = true) (h1 : clean b f = true) (h2 : clean c g = true) (h3 : clean d h = true)
    (r : 5 ≤ (pop a+pop b+pop c+pop d)) (q : 5 ≤ (pop e+pop f+pop g+pop h)) :
    3 ≤ pop a ∨ 3 ≤ pop b ∨ 3 ≤ pop c ∨ 3 ≤ pop d ∨ 3 ≤ pop e ∨ 3 ≤ pop f ∨ 3 ≤ pop g ∨ 3 ≤ pop h := by
  unfold clean pop at *
  bv_decide
def atom (j : I) : W := if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 4 else if j = 3 then 8 else if j = 4 then 16 else if j = 5 then 32 else if j = 6 then 64 else if j = 7 then 128 else 0
def get1 (j : I) (h1 : W) : W := if j = 8 then h1 else atom j
def get2 (j : I) (h1 : W) (h2 : W) : W := if j = 8 then h1 else if j = 9 then h2 else atom j
def get3 (j : I) (h1 : W) (h2 : W) (h3 : W) : W := if j = 8 then h1 else if j = 9 then h2 else if j = 10 then h3 else atom j
def inMask (f v : W) := (f &&& v) == f
def attainable (a b c f : W) : Bool :=
  inMask f (a ||| b) || inMask f (b ||| c) || inMask f (a ||| c) ||
  ([1,2,4,8,16,32,64,128] : List W).any (fun x =>
    inMask f (a ||| x) || inMask f (b ||| x) || inMask f (c ||| x))
theorem quad (x1 y1 : I) :
    let h1 := atom x1 ||| atom y1
    ¬ (attainable h1 0 0 7 = true ∧ attainable h1 0 0 11 = true ∧ attainable h1 0 0 13 = true ∧ attainable h1 0 0 14 = true) := by
  dsimp only [attainable, inMask, List.any_cons, List.any_nil, Bool.false_or, atom]
  bv_decide
theorem twoTriples (x1 y1 : I) :
    let h1 := atom x1 ||| atom y1
    ¬ (attainable h1 0 0 7 = true ∧ attainable h1 0 0 56 = true) := by
  dsimp only [attainable, inMask, List.any_cons, List.any_nil, Bool.false_or, atom]
  bv_decide
theorem quadAndTriple (x1 y1 : I) (x2 y2 : I) :
    let h1 := atom x1 ||| atom y1
    let h2 := get1 x2 h1 ||| get1 y2 h1
    ¬ (attainable h1 h2 0 7 = true ∧ attainable h1 h2 0 112 = true ∧ attainable h1 h2 0 176 = true ∧ attainable h1 h2 0 208 = true ∧ attainable h1 h2 0 224 = true) := by
  dsimp only [attainable, inMask, List.any_cons, List.any_nil, Bool.false_or, atom, get1]
  bv_decide
theorem twoQuads (x1 y1 : I) (x2 y2 : I) (x3 y3 : I) :
    let h1 := atom x1 ||| atom y1
    let h2 := get1 x2 h1 ||| get1 y2 h1
    let h3 := get2 x3 h1 h2 ||| get2 y3 h1 h2
    ¬ (attainable h1 h2 h3 7 = true ∧ attainable h1 h2 h3 11 = true ∧ attainable h1 h2 h3 13 = true ∧ attainable h1 h2 h3 14 = true ∧ attainable h1 h2 h3 112 = true ∧ attainable h1 h2 h3 176 = true ∧ attainable h1 h2 h3 208 = true ∧ attainable h1 h2 h3 224 = true) := by
  dsimp only [attainable, inMask, List.any_cons, List.any_nil, Bool.false_or, atom, get1, get2]
  bv_decide
end Eleven19222
