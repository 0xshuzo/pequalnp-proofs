import Mathlib
namespace RawCutBV
set_option maxHeartbeats 0
set_option maxRecDepth 20000
abbrev W := BitVec 16
def pop (m : W) : W :=
  let a := m-((m >>> 1) &&& 21845)
  let b := (a &&& 13107)+((a >>> 2) &&& 13107)
  let c := (b+(b >>> 4)) &&& 3855
  (c+(c >>> 8)) &&& 31
def t0 (v : W) : W :=
  if v=0 then 0 else if v=1 then 3 else if v=2 then 6 else if v=3 then 9 else if v=4 then 12 else if v=5 then 15 else if v=6 then 18 else if v=7 then 21 else 24
def t1 (v : W) : W :=
  if v=0 then 0 else if v=1 then 5 else if v=2 then 8 else if v=3 then 13 else if v=4 then 16 else if v=5 then 21 else if v=6 then 24 else if v=7 then 29 else 32
def t2 (v : W) : W :=
  if v=0 then 0 else if v=1 then 7 else if v=2 then 10 else if v=3 then 15 else if v=4 then 20 else if v=5 then 25 else if v=6 then 30 else if v=7 then 35 else 40
def t3 (v : W) : W :=
  if v=0 then 0 else if v=1 then 9 else if v=2 then 12 else if v=3 then 17 else if v=4 then 24 else if v=5 then 29 else if v=6 then 34 else if v=7 then 41 else 46
def t4 (v : W) : W :=
  if v=0 then 0 else if v=1 then 11 else if v=2 then 14 else if v=3 then 19 else if v=4 then 26 else if v=5 then 33 else if v=6 then 38 else if v=7 then 45 else 52
def t5 (v : W) : W :=
  if v=0 then 0 else if v=1 then 13 else if v=2 then 16 else if v=3 then 21 else if v=4 then 28 else if v=5 then 37 else if v=6 then 42 else if v=7 then 49 else 56
def t6 (v : W) : W :=
  if v=0 then 0 else if v=1 then 19 else if v=2 then 22 else if v=3 then 27 else if v=4 then 34 else if v=5 then 43 else if v=6 then 54 else if v=7 then 61 else 68
def t7 (v : W) : W :=
  if v=0 then 0 else if v=1 then 25 else if v=2 then 28 else if v=3 then 33 else if v=4 then 40 else if v=5 then 49 else if v=6 then 60 else if v=7 then 73 else 80
def t8 (v : W) : W :=
  if v=0 then 0 else if v=1 then 33 else if v=2 then 36 else if v=3 then 41 else if v=4 then 48 else if v=5 then 57 else if v=6 then 68 else if v=7 then 81 else 96
def t9 (v : W) : W :=
  if v=0 then 0 else if v=1 then 65 else if v=2 then 68 else if v=3 then 73 else if v=4 then 80 else if v=5 then 89 else if v=6 then 100 else if v=7 then 113 else 128
def enough (b l : W) : Bool :=
  let c := ~~~b
  let area := 6*pop b
  let a2 := 6*pop c
  let u0 := pop (b &&& 22)
  let v0 := 3-u0
  let u1 := pop (b &&& 41)
  let v1 := 3-u1
  let u2 := pop (b &&& 42)
  let v2 := 3-u2
  let u3 := pop (b &&& 21)
  let v3 := 3-u3
  let u4 := pop (b &&& 204)
  let v4 := 4-u4
  let u5 := pop (b &&& 3)
  let v5 := 2-u5
  let u6 := pop (b &&& 240)
  let v6 := 4-u6
  let u7 := pop (b &&& 3)
  let v7 := 2-u7
  let u8 := pop (b &&& 16128)
  let v8 := 6-u8
  let u9 := pop (b &&& 0)
  let v9 := 0-u9
  (l=0) || (decide (10≤l)) ||
  decide (2*l+area < (t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9)) ||
  decide (2*(10-l)+a2 < (t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  decide (4*l+area < (t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9)) ||
  decide (4*(10-l)+a2 < (t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  decide (6*l+area < (t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9)) ||
  decide (6*(10-l)+a2 < (t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  decide (8*l+area < (t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9)) ||
  decide (8*(10-l)+a2 < (t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  decide (10*l+area < (t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9)) ||
  decide (10*(10-l)+a2 < (t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  decide (12*l+area < (t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9)) ||
  decide (12*(10-l)+a2 < (t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  decide (18*l+area < (t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9)) ||
  decide (18*(10-l)+a2 < (t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  decide (24*l+area < (t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9)) ||
  decide (24*(10-l)+a2 < (t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  decide (32*l+area < (t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9)) ||
  decide (32*(10-l)+a2 < (t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  decide (64*l+area < (t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9)) ||
  decide (64*(10-l)+a2 < (t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9))
theorem all (b l : W) : enough b l=true := by
   unfold enough pop t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
   bv_decide (config := {timeout := 100})
end RawCutBV
