import Mathlib
namespace ParityTree
abbrev CutMask := BitVec 16
set_option maxRecDepth 90000
set_option maxHeartbeats 0
private def data (id : Fin 15) (col : Bool) : Fin 10 → CutMask :=
  match id.val,col with
  | 0, true => ![22,41,42,21,204,3,240,3,16128,0]
  | 0, false => ![22,41,21,42,51,12,15,48,63,0]
  | 1, true => ![262,105,650,21,1164,19,4336,6,28416,1]
  | 1, false => ![262,105,325,42,291,76,271,96,111,256]
  | 2, true => ![26754,37953,43138,21569,49164,13104,49200,3852,49920,252]
  | 2, false => ![26754,37953,21569,43138,12291,52416,3075,61632,195,64512]
  | 3, true => ![26756,37921,43018,21584,49284,13089,49232,3850,42240,252]
  | 3, false => ![26756,37921,21509,43168,12321,52356,3077,61600,165,64512]
  | 4, true => ![26752,37921,43010,21584,49284,13088,49168,3850,41216,252]
  | 4, false => ![26752,37921,21505,43168,12321,52352,3073,61600,161,64512]
  | 5, true => ![26754,37889,43010,21569,49164,13088,49200,3848,33536,252]
  | 5, false => ![26754,37889,21505,43138,12291,52352,3075,61568,131,64512]
  | 6, true => ![386,577,642,321,3084,48,12336,12,49920,3]
  | 6, false => ![386,577,321,642,771,192,771,192,195,768]
  | 7, true => ![388,577,650,320,3076,49,12368,12,50432,3]
  | 7, false => ![388,577,325,640,769,196,773,192,197,768]
  | 8, true => ![390,577,650,321,3084,49,12400,12,50944,3]
  | 8, false => ![390,577,325,642,771,196,775,192,199,768]
  | 9, true => ![404,576,680,320,3136,49,12352,13,54272,3]
  | 9, false => ![404,576,340,640,784,196,772,208,212,768]
  | 10, true => ![404,577,682,320,3140,49,12368,13,54528,3]
  | 10, false => ![404,577,341,640,785,196,773,208,213,768]
  | 11, true => ![400,585,674,324,3140,50,12432,13,55552,3]
  | 11, false => ![400,585,337,648,785,200,777,208,217,768]
  | 12, true => ![404,584,680,324,3136,51,12480,13,56320,3]
  | 12, false => ![404,584,340,648,784,204,780,208,220,768]
  | 13, true => ![26752,36865,40962,21568,49156,12832,32784,3848,33024,248]
  | 13, false => ![26752,36865,20481,43136,12289,51328,2049,61568,129,63488]
  | 14, true => ![400,1569,2594,336,3268,288,28688,11,45312,7]
  | 14, false => ![400,1569,1297,672,817,1152,1793,176,177,1792]
  | _,_ => fun _ => 0
private def rootMask : Fin 15 → CutMask := ![63,367,828,858,862,892,963,965,967,980,981,985,988,1918,1969]
private def leftBudget : Fin 15 → CutMask := ![10,12,10,10,12,12,10,10,12,10,12,12,12,15,12]
private def hardRows : Fin 15 → CutMask := ![63,367,64707,64677,64673,64643,963,965,967,980,981,985,988,63617,1969]
private def hardCap : Fin 15 → CutMask := ![10,12,17,17,15,15,10,10,12,10,12,12,12,12,12]
private def swapSide : Fin 15 → Bool := ![false,false,true,true,true,true,false,false,false,false,false,false,false,true,false]
private def hardSize : Fin 15 → CutMask := ![6,7,10,10,9,9,6,6,7,6,7,7,7,7,7]
private def fullDirs : Fin 10 → CutMask := ![27030,38505,21845,43690,13107,52428,3855,61680,255,65280]

private def bvCount (m : CutMask) : CutMask :=
  let a := m-((m >>> 1) &&& 21845)
  let b := (a &&& 13107)+((a >>> 2) &&& 13107)
  let c := (b+(b >>> 4)) &&& 3855
  (c+(c >>> 8)) &&& 31
private def t0 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 3 else if v=2 then 6 else if v=3 then 9 else if v=4 then 12 else if v=5 then 15 else if v=6 then 18 else if v=7 then 21 else 24
private def t1 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 5 else if v=2 then 8 else if v=3 then 13 else if v=4 then 16 else if v=5 then 21 else if v=6 then 24 else if v=7 then 29 else 32
private def t2 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 7 else if v=2 then 10 else if v=3 then 15 else if v=4 then 20 else if v=5 then 25 else if v=6 then 30 else if v=7 then 35 else 40
private def t3 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 9 else if v=2 then 12 else if v=3 then 17 else if v=4 then 24 else if v=5 then 29 else if v=6 then 34 else if v=7 then 41 else 46
private def t4 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 11 else if v=2 then 14 else if v=3 then 19 else if v=4 then 26 else if v=5 then 33 else if v=6 then 38 else if v=7 then 45 else 52
private def t5 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 13 else if v=2 then 16 else if v=3 then 21 else if v=4 then 28 else if v=5 then 37 else if v=6 then 42 else if v=7 then 49 else 56
private def t6 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 19 else if v=2 then 22 else if v=3 then 27 else if v=4 then 34 else if v=5 then 43 else if v=6 then 54 else if v=7 then 61 else 68
private def t7 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 25 else if v=2 then 28 else if v=3 then 33 else if v=4 then 40 else if v=5 then 49 else if v=6 then 60 else if v=7 then 73 else 80
private def t8 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 33 else if v=2 then 36 else if v=3 then 41 else if v=4 then 48 else if v=5 then 57 else if v=6 then 68 else if v=7 then 81 else 96
private def t9 (v : CutMask) : CutMask :=
  if v=0 then 0 else if v=1 then 65 else if v=2 then 68 else if v=3 then 73 else if v=4 then 80 else if v=5 then 89 else if v=6 then 100 else if v=7 then 113 else 128
private def bvWeight (i : Fin 10) : CutMask → CutMask :=
  match i.val with
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | 7 => t7
  | 8 => t8
  | _ => t9
private def rate : Fin 10 → CutMask := ![2,4,6,8,10,12,18,24,32,64]
private def addTen (v : Fin 10 → CutMask) : CutMask := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def orTen (v : Fin 10 → Bool) : Bool := v 0 || v 1 || v 2 || v 3 || v 4 || v 5 || v 6 || v 7 || v 8 || v 9

private def violations (v : Fin 10 → CutMask) (a l : CutMask) (f : Fin 10) : Bool :=
  decide (rate f*l+a < addTen (fun j => bvWeight f (v j)))
private def passes (dirs : Fin 10 → CutMask) (packet factor cap m l : CutMask) : Bool :=
  let b := bvCount (m &&& packet)
  let u := fun j => bvCount (m &&& dirs j)
  let v := fun j => bvCount (dirs j) - u j
  (l==0) || decide (cap≤l) || orTen (fun f =>
    violations u (factor*b) l f || violations v (factor*(bvCount packet-b)) (cap-l) f)
private def hardTest (id : Fin 15) (col : Bool) (m l : CutMask) :=
  passes (data id col) (if col then 65535 else hardRows id)
    (if col then hardSize id else 16) (hardCap id) m l
private def move0 (m : CutMask) := (m &&& 16385) ||| ((m &&& 10) <<< 2) ||| ((m &&& 36) <<< 4) ||| ((m &&& 80) <<< 6) ||| ((m &&& 128) <<< 8) ||| ((m &&& 1280) >>> 6) ||| ((m &&& 512) >>> 8) ||| ((m &&& 6144) >>> 4) ||| ((m &&& 40960) >>> 2)
private def move1 (m : CutMask) := ((m &&& 2113) <<< 1) ||| ((m &&& 4226) >>> 1) ||| ((m &&& 12) <<< 2) ||| ((m &&& 48) >>> 2) ||| (m &&& 49920) ||| ((m &&& 1024) <<< 3) ||| ((m &&& 8192) >>> 3)
private def move2 (m : CutMask) := (m &&& 6273) ||| ((m &&& 8194) <<< 2) ||| ((m &&& 49164) >>> 1) ||| ((m &&& 816) <<< 1) ||| ((m &&& 1088) >>> 2)
private def move3 (m : CutMask) := ((m &&& 21845) <<< 1) ||| ((m &&& 43690) >>> 1)
private def move4 (m : CutMask) := ((m &&& 257) <<< 7) ||| ((m &&& 514) <<< 5) ||| ((m &&& 5140) <<< 1) ||| ((m &&& 10280) >>> 1) ||| ((m &&& 16448) >>> 5) ||| ((m &&& 32896) >>> 7)
private def move5 (m : CutMask) := (m &&& 15555) ||| ((m &&& 16660) <<< 1) ||| ((m &&& 33320) >>> 1)
private def move6 (m : CutMask) := ((m &&& 4161) <<< 3) ||| ((m &&& 8322) <<< 1) ||| ((m &&& 49932) >>> 2) ||| ((m &&& 48) <<< 6) ||| ((m &&& 1024) >>> 5) ||| ((m &&& 2048) >>> 7)
private def move7 (m : CutMask) := (m &&& 39321) ||| ((m &&& 8738) <<< 1) ||| ((m &&& 17476) >>> 1)
private def move8 (m : CutMask) := (m &&& 50115) ||| ((m &&& 3084) <<< 2) ||| ((m &&& 12336) >>> 2)
private def move9 (m : CutMask) := ((m &&& 17) <<< 11) ||| ((m &&& 34) <<< 9) ||| ((m &&& 68) <<< 7) ||| ((m &&& 136) <<< 5) ||| ((m &&& 4352) >>> 5) ||| ((m &&& 8704) >>> 7) ||| ((m &&& 17408) >>> 9) ||| ((m &&& 34816) >>> 11)
private def move10 (m : CutMask) := ((m &&& 9) <<< 9) ||| ((m &&& 2) <<< 12) ||| ((m &&& 4) <<< 6) ||| ((m &&& 144) <<< 7) ||| ((m &&& 32) <<< 10) ||| ((m &&& 64) <<< 4) ||| ((m &&& 2304) >>> 7) ||| ((m &&& 512) >>> 4) ||| ((m &&& 1024) >>> 10) ||| ((m &&& 36864) >>> 9) ||| ((m &&& 8192) >>> 6) ||| ((m &&& 16384) >>> 12)
private def move11 (m : CutMask) := (m &&& 33825) ||| ((m &&& 2114) <<< 3) ||| ((m &&& 132) <<< 6) ||| ((m &&& 8) <<< 9) ||| ((m &&& 16912) >>> 3) ||| ((m &&& 8448) >>> 6) ||| ((m &&& 4096) >>> 9)
private def move12 (m : CutMask) := ((m &&& 129) <<< 8) ||| ((m &&& 2) <<< 11) ||| ((m &&& 4) <<< 12) ||| ((m &&& 8) <<< 7) ||| ((m &&& 16) <<< 9) ||| ((m &&& 32) <<< 4) ||| ((m &&& 64) <<< 5) ||| ((m &&& 256) >>> 4) ||| ((m &&& 512) >>> 9) ||| ((m &&& 9216) >>> 8) ||| ((m &&& 2048) >>> 5) ||| ((m &&& 4096) >>> 11) ||| ((m &&& 16384) >>> 7) ||| ((m &&& 32768) >>> 12)
private def move13 (m : CutMask) := ((m &&& 20485) <<< 1) ||| ((m &&& 40970) >>> 1) ||| ((m &&& 80) <<< 5) ||| ((m &&& 160) <<< 3) ||| ((m &&& 1280) >>> 3) ||| ((m &&& 2560) >>> 5)
private def move14 (m : CutMask) := ((m &&& 18761) <<< 1) ||| ((m &&& 37522) >>> 1) ||| ((m &&& 1028) <<< 3) ||| ((m &&& 8224) >>> 3)
private def move15 (m : CutMask) := (m &&& 36873) ||| ((m &&& 8194) <<< 1) ||| ((m &&& 16388) >>> 1) ||| ((m &&& 144) <<< 4) ||| ((m &&& 32) <<< 5) ||| ((m &&& 64) <<< 3) ||| ((m &&& 2304) >>> 4) ||| ((m &&& 512) >>> 3) ||| ((m &&& 1024) >>> 5)
private def move16 (m : CutMask) := ((m &&& 1) <<< 13) ||| ((m &&& 2) <<< 8) ||| ((m &&& 4) <<< 10) ||| ((m &&& 8) <<< 5) ||| ((m &&& 16) <<< 1) ||| ((m &&& 32) >>> 4) ||| ((m &&& 64) >>> 2) ||| ((m &&& 128) >>> 7) ||| ((m &&& 256) <<< 7) ||| ((m &&& 512) <<< 2) ||| ((m &&& 1024) <<< 4) ||| ((m &&& 2048) >>> 1) ||| ((m &&& 4096) >>> 5) ||| ((m &&& 8192) >>> 10) ||| ((m &&& 16384) >>> 8) ||| ((m &&& 32768) >>> 13)
private def moves (j : Fin 17) : CutMask → CutMask :=
  match j.val with
  | 0 => move0
  | 1 => move1
  | 2 => move2
  | 3 => move3
  | 4 => move4
  | 5 => move5
  | 6 => move6
  | 7 => move7
  | 8 => move8
  | 9 => move9
  | 10 => move10
  | 11 => move11
  | 12 => move12
  | 13 => move13
  | 14 => move14
  | 15 => move15
  | _ => move16
private def can (m : CutMask) : Bool := decide (m≤~~~m) &&
  (decide (m≤ move0 m) && decide (m≤~~~(move0 m))) &&
  (decide (m≤ move1 m) && decide (m≤~~~(move1 m))) &&
  (decide (m≤ move2 m) && decide (m≤~~~(move2 m))) &&
  (decide (m≤ move3 m) && decide (m≤~~~(move3 m))) &&
  (decide (m≤ move4 m) && decide (m≤~~~(move4 m))) &&
  (decide (m≤ move5 m) && decide (m≤~~~(move5 m))) &&
  (decide (m≤ move6 m) && decide (m≤~~~(move6 m))) &&
  (decide (m≤ move7 m) && decide (m≤~~~(move7 m))) &&
  (decide (m≤ move8 m) && decide (m≤~~~(move8 m))) &&
  (decide (m≤ move9 m) && decide (m≤~~~(move9 m))) &&
  (decide (m≤ move10 m) && decide (m≤~~~(move10 m))) &&
  (decide (m≤ move11 m) && decide (m≤~~~(move11 m))) &&
  (decide (m≤ move12 m) && decide (m≤~~~(move12 m))) &&
  (decide (m≤ move13 m) && decide (m≤~~~(move13 m))) &&
  (decide (m≤ move14 m) && decide (m≤~~~(move14 m))) &&
  (decide (m≤ move15 m) && decide (m≤~~~(move15 m))) &&
  (decide (m≤ move16 m) && decide (m≤~~~(move16 m)))
private def caseFound (m l : CutMask) : Bool :=
  ((m==63) && (l==10)) ||
  ((m==367) && (l==12)) ||
  ((m==828) && (l==10)) ||
  ((m==858) && (l==10)) ||
  ((m==862) && (l==12)) ||
  ((m==892) && (l==12)) ||
  ((m==963) && (l==10)) ||
  ((m==965) && (l==10)) ||
  ((m==967) && (l==12)) ||
  ((m==980) && (l==10)) ||
  ((m==981) && (l==12)) ||
  ((m==985) && (l==12)) ||
  ((m==988) && (l==12)) ||
  ((m==1918) && (l==15)) ||
  ((m==1969) && (l==12))
private theorem use3C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p7 || p13))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small3C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43018)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13089)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49232)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 42240)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9))
private theorem checked3C (m l : CutMask) : small3C m l=true := by
  unfold small3C bvCount t3 t6
  bv_decide (config := {timeout := 180})
private def flat3C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43018)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13089)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49232)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 42240)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_3_1 (m l : CutMask) : hardTest 3 true m l=true := by
  change flat3C m l=true
  unfold flat3C
  apply use3C
  exact checked3C m l
private theorem use2R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small2R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64707)
  let bb := 16*(10-bvCount (m &&& 64707))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21569)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52416)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61632)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked2R (m l : CutMask) : small2R m l=true := by
  unfold small2R bvCount t4
  bv_decide (config := {timeout := 180})
private def flat2R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64707)
  let bb := 16*(10-bvCount (m &&& 64707))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21569)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52416)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61632)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(17-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(17-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(17-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(17-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(17-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(17-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(17-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(17-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_2_0 (m l : CutMask) : hardTest 2 false m l=true := by
  change flat2R m l=true
  unfold flat2R
  apply use2R
  exact checked2R m l
end ParityTree
