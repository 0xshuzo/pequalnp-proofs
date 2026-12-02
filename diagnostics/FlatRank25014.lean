import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace PEqualNP.Outside.FlatRank25014
abbrev W := BitVec 8
abbrev N := BitVec 5
def accepted (x : W) : Bool :=
  (x &&& (x >>> 1) &&& 85) != 0
def heavy (x : W) : Bool := x &&& (x-1) != 0
def agrees (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : W) : Bool :=
    (accepted (r0 ||| c0) == false) &&
    (accepted (r0 ||| c1) == true) &&
    (accepted (r0 ||| c2) == false) &&
    (accepted (r0 ||| c3) == true) &&
    (accepted (r0 ||| c4) == false) &&
    (accepted (r0 ||| c5) == true) &&
    (accepted (r0 ||| c6) == true) &&
    (accepted (r0 ||| c7) == false) &&
    (accepted (r1 ||| c0) == false) &&
    (accepted (r1 ||| c1) == true) &&
    (accepted (r1 ||| c2) == true) &&
    (accepted (r1 ||| c3) == false) &&
    (accepted (r1 ||| c4) == true) &&
    (accepted (r1 ||| c5) == false) &&
    (accepted (r1 ||| c6) == false) &&
    (accepted (r1 ||| c7) == true) &&
    (accepted (r2 ||| c0) == true) &&
    (accepted (r2 ||| c1) == false) &&
    (accepted (r2 ||| c2) == true) &&
    (accepted (r2 ||| c3) == false) &&
    (accepted (r2 ||| c4) == true) &&
    (accepted (r2 ||| c5) == false) &&
    (accepted (r2 ||| c6) == true) &&
    (accepted (r2 ||| c7) == false) &&
    (accepted (r3 ||| c0) == true) &&
    (accepted (r3 ||| c1) == false) &&
    (accepted (r3 ||| c2) == true) &&
    (accepted (r3 ||| c3) == false) &&
    (accepted (r3 ||| c4) == false) &&
    (accepted (r3 ||| c5) == true) &&
    (accepted (r3 ||| c6) == false) &&
    (accepted (r3 ||| c7) == true) &&
    (accepted (r4 ||| c0) == true) &&
    (accepted (r4 ||| c1) == false) &&
    (accepted (r4 ||| c2) == true) &&
    (accepted (r4 ||| c3) == true) &&
    (accepted (r4 ||| c4) == true) &&
    (accepted (r4 ||| c5) == false) &&
    (accepted (r4 ||| c6) == false) &&
    (accepted (r4 ||| c7) == false) &&
    (accepted (r5 ||| c0) == false) &&
    (accepted (r5 ||| c1) == true) &&
    (accepted (r5 ||| c2) == false) &&
    (accepted (r5 ||| c3) == false) &&
    (accepted (r5 ||| c4) == false) &&
    (accepted (r5 ||| c5) == true) &&
    (accepted (r5 ||| c6) == true) &&
    (accepted (r5 ||| c7) == true) &&
    (accepted (r6 ||| c0) == false) &&
    (accepted (r6 ||| c1) == true) &&
    (accepted (r6 ||| c2) == false) &&
    (accepted (r6 ||| c3) == true) &&
    (accepted (r6 ||| c4) == true) &&
    (accepted (r6 ||| c5) == true) &&
    (accepted (r6 ||| c6) == false) &&
    (accepted (r6 ||| c7) == false) &&
    (accepted (r7 ||| c0) == true) &&
    (accepted (r7 ||| c1) == false) &&
    (accepted (r7 ||| c2) == false) &&
    (accepted (r7 ||| c3) == true) &&
    (accepted (r7 ||| c4) == false) &&
    (accepted (r7 ||| c5) == false) &&
    (accepted (r7 ||| c6) == true) &&
    (accepted (r7 ||| c7) == true)
def good (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : W) : Bool :=
    ((r0 != 0) && !(accepted r0)) &&
    ((r1 != 0) && !(accepted r1)) &&
    ((r2 != 0) && !(accepted r2)) &&
    ((r3 != 0) && !(accepted r3)) &&
    ((r4 != 0) && !(accepted r4)) &&
    ((r5 != 0) && !(accepted r5)) &&
    ((r6 != 0) && !(accepted r6)) &&
    ((r7 != 0) && !(accepted r7)) &&
    ((c0 != 0) && !(accepted c0)) &&
    ((c1 != 0) && !(accepted c1)) &&
    ((c2 != 0) && !(accepted c2)) &&
    ((c3 != 0) && !(accepted c3)) &&
    ((c4 != 0) && !(accepted c4)) &&
    ((c5 != 0) && !(accepted c5)) &&
    ((c6 != 0) && !(accepted c6)) &&
    ((c7 != 0) && !(accepted c7))
def signatureCount (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : W) : N :=
  (if heavy r0 then 1 else 0) +
  (if heavy r1 then 1 else 0) +
  (if heavy r2 then 1 else 0) +
  (if heavy r3 then 1 else 0) +
  (if heavy r4 then 1 else 0) +
  (if heavy r5 then 1 else 0) +
  (if heavy r6 then 1 else 0) +
  (if heavy r7 then 1 else 0) +
  (if heavy c0 && (c0 != r0) && (c0 != r1) && (c0 != r2) && (c0 != r3) && (c0 != r4) && (c0 != r5) && (c0 != r6) && (c0 != r7) then 1 else 0) +
  (if heavy c1 && (c1 != r0) && (c1 != r1) && (c1 != r2) && (c1 != r3) && (c1 != r4) && (c1 != r5) && (c1 != r6) && (c1 != r7) then 1 else 0) +
  (if heavy c2 && (c2 != r0) && (c2 != r1) && (c2 != r2) && (c2 != r3) && (c2 != r4) && (c2 != r5) && (c2 != r6) && (c2 != r7) then 1 else 0) +
  (if heavy c3 && (c3 != r0) && (c3 != r1) && (c3 != r2) && (c3 != r3) && (c3 != r4) && (c3 != r5) && (c3 != r6) && (c3 != r7) then 1 else 0) +
  (if heavy c4 && (c4 != r0) && (c4 != r1) && (c4 != r2) && (c4 != r3) && (c4 != r4) && (c4 != r5) && (c4 != r6) && (c4 != r7) then 1 else 0) +
  (if heavy c5 && (c5 != r0) && (c5 != r1) && (c5 != r2) && (c5 != r3) && (c5 != r4) && (c5 != r5) && (c5 != r6) && (c5 != r7) then 1 else 0) +
  (if heavy c6 && (c6 != r0) && (c6 != r1) && (c6 != r2) && (c6 != r3) && (c6 != r4) && (c6 != r5) && (c6 != r6) && (c6 != r7) then 1 else 0) +
  (if heavy c7 && (c7 != r0) && (c7 != r1) && (c7 != r2) && (c7 != r3) && (c7 != r4) && (c7 != r5) && (c7 != r6) && (c7 != r7) then 1 else 0)

set_option maxRecDepth 20000 in
theorem admissible (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : W) (h : agrees r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 = true) :
    good r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 = true := by
  unfold agrees accepted at h
  unfold good accepted
  bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedFlatRank (r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 : W) (h : agrees r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 = true) :
    (13 : N) ≤ signatureCount r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 := by
  have hv := admissible r0 r1 r2 r3 r4 r5 r6 r7 c0 c1 c2 c3 c4 c5 c6 c7 h
  unfold agrees accepted at h
  unfold good accepted at hv
  unfold signatureCount heavy
  bv_decide (config := { timeout := 300 })

end PEqualNP.Outside.FlatRank25014
