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
private def rootPoss (m : CutMask) : Bool :=
  (m==0) ||
  (m==1) ||
  (m==3) ||
  (m==7) ||
  (m==15) ||
  (m==23) ||
  (m==24) ||
  (m==25) ||
  (m==27) ||
  (m==30) ||
  (m==31) ||
  (m==60) ||
  (m==61) ||
  (m==63) ||
  (m==126) ||
  (m==127) ||
  (m==255) ||
  (m==279) ||
  (m==280) ||
  (m==281) ||
  (m==282) ||
  (m==283) ||
  (m==286) ||
  (m==287) ||
  (m==300) ||
  (m==301) ||
  (m==303) ||
  (m==316) ||
  (m==317) ||
  (m==319) ||
  (m==360) ||
  (m==361) ||
  (m==362) ||
  (m==363) ||
  (m==366) ||
  (m==367) ||
  (m==382) ||
  (m==383) ||
  (m==488) ||
  (m==489) ||
  (m==491) ||
  (m==494) ||
  (m==495) ||
  (m==828) ||
  (m==829) ||
  (m==831) ||
  (m==854) ||
  (m==855) ||
  (m==856) ||
  (m==857) ||
  (m==858) ||
  (m==859) ||
  (m==862) ||
  (m==863) ||
  (m==892) ||
  (m==893) ||
  (m==894) ||
  (m==895) ||
  (m==960) ||
  (m==961) ||
  (m==963) ||
  (m==965) ||
  (m==967) ||
  (m==975) ||
  (m==980) ||
  (m==981) ||
  (m==983) ||
  (m==984) ||
  (m==985) ||
  (m==987) ||
  (m==988) ||
  (m==989) ||
  (m==990) ||
  (m==1020) ||
  (m==1021) ||
  (m==1910) ||
  (m==1918) ||
  (m==1968) ||
  (m==1969) ||
  (m==1971) ||
  (m==1972) ||
  (m==1973) ||
  (m==1974) ||
  (m==1980) ||
  (m==2032) ||
  (m==2033) ||
  (m==2034) ||
  (m==4080) ||
  (m==6014) ||
  (m==6030) ||
  (m==6040) ||
  (m==6042) ||
  (m==6076) ||
  (m==6632) ||
  (m==6633) ||
  (m==7128) ||
  (m==15555)
private theorem canonKnown (m : CutMask) (c : can m=true) : rootPoss m=true := by
  unfold can move0 move1 move2 move3 move4 move5 move6 move7 move8 move9 move10 move11 move12 move13 move14 move15 move16 at c
  unfold rootPoss
  bv_decide (config := {timeout := 120})
private theorem firstCell0 : ∀ j : Fin 27, passes fullDirs 65535 16 27 0 (BitVec.ofNat 16 j.val) || caseFound 0 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell1 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1 (BitVec.ofNat 16 j.val) || caseFound 1 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell2 : ∀ j : Fin 27, passes fullDirs 65535 16 27 3 (BitVec.ofNat 16 j.val) || caseFound 3 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell3 : ∀ j : Fin 27, passes fullDirs 65535 16 27 7 (BitVec.ofNat 16 j.val) || caseFound 7 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell4 : ∀ j : Fin 27, passes fullDirs 65535 16 27 15 (BitVec.ofNat 16 j.val) || caseFound 15 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell5 : ∀ j : Fin 27, passes fullDirs 65535 16 27 23 (BitVec.ofNat 16 j.val) || caseFound 23 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell6 : ∀ j : Fin 27, passes fullDirs 65535 16 27 24 (BitVec.ofNat 16 j.val) || caseFound 24 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell7 : ∀ j : Fin 27, passes fullDirs 65535 16 27 25 (BitVec.ofNat 16 j.val) || caseFound 25 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell8 : ∀ j : Fin 27, passes fullDirs 65535 16 27 27 (BitVec.ofNat 16 j.val) || caseFound 27 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell9 : ∀ j : Fin 27, passes fullDirs 65535 16 27 30 (BitVec.ofNat 16 j.val) || caseFound 30 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell10 : ∀ j : Fin 27, passes fullDirs 65535 16 27 31 (BitVec.ofNat 16 j.val) || caseFound 31 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell11 : ∀ j : Fin 27, passes fullDirs 65535 16 27 60 (BitVec.ofNat 16 j.val) || caseFound 60 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell12 : ∀ j : Fin 27, passes fullDirs 65535 16 27 61 (BitVec.ofNat 16 j.val) || caseFound 61 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell13 : ∀ j : Fin 27, passes fullDirs 65535 16 27 63 (BitVec.ofNat 16 j.val) || caseFound 63 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell14 : ∀ j : Fin 27, passes fullDirs 65535 16 27 126 (BitVec.ofNat 16 j.val) || caseFound 126 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell15 : ∀ j : Fin 27, passes fullDirs 65535 16 27 127 (BitVec.ofNat 16 j.val) || caseFound 127 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell16 : ∀ j : Fin 27, passes fullDirs 65535 16 27 255 (BitVec.ofNat 16 j.val) || caseFound 255 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell17 : ∀ j : Fin 27, passes fullDirs 65535 16 27 279 (BitVec.ofNat 16 j.val) || caseFound 279 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell18 : ∀ j : Fin 27, passes fullDirs 65535 16 27 280 (BitVec.ofNat 16 j.val) || caseFound 280 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell19 : ∀ j : Fin 27, passes fullDirs 65535 16 27 281 (BitVec.ofNat 16 j.val) || caseFound 281 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell20 : ∀ j : Fin 27, passes fullDirs 65535 16 27 282 (BitVec.ofNat 16 j.val) || caseFound 282 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell21 : ∀ j : Fin 27, passes fullDirs 65535 16 27 283 (BitVec.ofNat 16 j.val) || caseFound 283 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell22 : ∀ j : Fin 27, passes fullDirs 65535 16 27 286 (BitVec.ofNat 16 j.val) || caseFound 286 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell23 : ∀ j : Fin 27, passes fullDirs 65535 16 27 287 (BitVec.ofNat 16 j.val) || caseFound 287 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell24 : ∀ j : Fin 27, passes fullDirs 65535 16 27 300 (BitVec.ofNat 16 j.val) || caseFound 300 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell25 : ∀ j : Fin 27, passes fullDirs 65535 16 27 301 (BitVec.ofNat 16 j.val) || caseFound 301 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell26 : ∀ j : Fin 27, passes fullDirs 65535 16 27 303 (BitVec.ofNat 16 j.val) || caseFound 303 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell27 : ∀ j : Fin 27, passes fullDirs 65535 16 27 316 (BitVec.ofNat 16 j.val) || caseFound 316 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell28 : ∀ j : Fin 27, passes fullDirs 65535 16 27 317 (BitVec.ofNat 16 j.val) || caseFound 317 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell29 : ∀ j : Fin 27, passes fullDirs 65535 16 27 319 (BitVec.ofNat 16 j.val) || caseFound 319 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell30 : ∀ j : Fin 27, passes fullDirs 65535 16 27 360 (BitVec.ofNat 16 j.val) || caseFound 360 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell31 : ∀ j : Fin 27, passes fullDirs 65535 16 27 361 (BitVec.ofNat 16 j.val) || caseFound 361 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell32 : ∀ j : Fin 27, passes fullDirs 65535 16 27 362 (BitVec.ofNat 16 j.val) || caseFound 362 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell33 : ∀ j : Fin 27, passes fullDirs 65535 16 27 363 (BitVec.ofNat 16 j.val) || caseFound 363 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell34 : ∀ j : Fin 27, passes fullDirs 65535 16 27 366 (BitVec.ofNat 16 j.val) || caseFound 366 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell35 : ∀ j : Fin 27, passes fullDirs 65535 16 27 367 (BitVec.ofNat 16 j.val) || caseFound 367 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell36 : ∀ j : Fin 27, passes fullDirs 65535 16 27 382 (BitVec.ofNat 16 j.val) || caseFound 382 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell37 : ∀ j : Fin 27, passes fullDirs 65535 16 27 383 (BitVec.ofNat 16 j.val) || caseFound 383 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell38 : ∀ j : Fin 27, passes fullDirs 65535 16 27 488 (BitVec.ofNat 16 j.val) || caseFound 488 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell39 : ∀ j : Fin 27, passes fullDirs 65535 16 27 489 (BitVec.ofNat 16 j.val) || caseFound 489 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell40 : ∀ j : Fin 27, passes fullDirs 65535 16 27 491 (BitVec.ofNat 16 j.val) || caseFound 491 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell41 : ∀ j : Fin 27, passes fullDirs 65535 16 27 494 (BitVec.ofNat 16 j.val) || caseFound 494 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell42 : ∀ j : Fin 27, passes fullDirs 65535 16 27 495 (BitVec.ofNat 16 j.val) || caseFound 495 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell43 : ∀ j : Fin 27, passes fullDirs 65535 16 27 828 (BitVec.ofNat 16 j.val) || caseFound 828 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell44 : ∀ j : Fin 27, passes fullDirs 65535 16 27 829 (BitVec.ofNat 16 j.val) || caseFound 829 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell45 : ∀ j : Fin 27, passes fullDirs 65535 16 27 831 (BitVec.ofNat 16 j.val) || caseFound 831 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell46 : ∀ j : Fin 27, passes fullDirs 65535 16 27 854 (BitVec.ofNat 16 j.val) || caseFound 854 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell47 : ∀ j : Fin 27, passes fullDirs 65535 16 27 855 (BitVec.ofNat 16 j.val) || caseFound 855 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell48 : ∀ j : Fin 27, passes fullDirs 65535 16 27 856 (BitVec.ofNat 16 j.val) || caseFound 856 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell49 : ∀ j : Fin 27, passes fullDirs 65535 16 27 857 (BitVec.ofNat 16 j.val) || caseFound 857 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell50 : ∀ j : Fin 27, passes fullDirs 65535 16 27 858 (BitVec.ofNat 16 j.val) || caseFound 858 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell51 : ∀ j : Fin 27, passes fullDirs 65535 16 27 859 (BitVec.ofNat 16 j.val) || caseFound 859 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell52 : ∀ j : Fin 27, passes fullDirs 65535 16 27 862 (BitVec.ofNat 16 j.val) || caseFound 862 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell53 : ∀ j : Fin 27, passes fullDirs 65535 16 27 863 (BitVec.ofNat 16 j.val) || caseFound 863 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell54 : ∀ j : Fin 27, passes fullDirs 65535 16 27 892 (BitVec.ofNat 16 j.val) || caseFound 892 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell55 : ∀ j : Fin 27, passes fullDirs 65535 16 27 893 (BitVec.ofNat 16 j.val) || caseFound 893 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell56 : ∀ j : Fin 27, passes fullDirs 65535 16 27 894 (BitVec.ofNat 16 j.val) || caseFound 894 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell57 : ∀ j : Fin 27, passes fullDirs 65535 16 27 895 (BitVec.ofNat 16 j.val) || caseFound 895 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell58 : ∀ j : Fin 27, passes fullDirs 65535 16 27 960 (BitVec.ofNat 16 j.val) || caseFound 960 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell59 : ∀ j : Fin 27, passes fullDirs 65535 16 27 961 (BitVec.ofNat 16 j.val) || caseFound 961 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell60 : ∀ j : Fin 27, passes fullDirs 65535 16 27 963 (BitVec.ofNat 16 j.val) || caseFound 963 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell61 : ∀ j : Fin 27, passes fullDirs 65535 16 27 965 (BitVec.ofNat 16 j.val) || caseFound 965 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell62 : ∀ j : Fin 27, passes fullDirs 65535 16 27 967 (BitVec.ofNat 16 j.val) || caseFound 967 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell63 : ∀ j : Fin 27, passes fullDirs 65535 16 27 975 (BitVec.ofNat 16 j.val) || caseFound 975 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell64 : ∀ j : Fin 27, passes fullDirs 65535 16 27 980 (BitVec.ofNat 16 j.val) || caseFound 980 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell65 : ∀ j : Fin 27, passes fullDirs 65535 16 27 981 (BitVec.ofNat 16 j.val) || caseFound 981 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell66 : ∀ j : Fin 27, passes fullDirs 65535 16 27 983 (BitVec.ofNat 16 j.val) || caseFound 983 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell67 : ∀ j : Fin 27, passes fullDirs 65535 16 27 984 (BitVec.ofNat 16 j.val) || caseFound 984 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell68 : ∀ j : Fin 27, passes fullDirs 65535 16 27 985 (BitVec.ofNat 16 j.val) || caseFound 985 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell69 : ∀ j : Fin 27, passes fullDirs 65535 16 27 987 (BitVec.ofNat 16 j.val) || caseFound 987 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell70 : ∀ j : Fin 27, passes fullDirs 65535 16 27 988 (BitVec.ofNat 16 j.val) || caseFound 988 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell71 : ∀ j : Fin 27, passes fullDirs 65535 16 27 989 (BitVec.ofNat 16 j.val) || caseFound 989 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell72 : ∀ j : Fin 27, passes fullDirs 65535 16 27 990 (BitVec.ofNat 16 j.val) || caseFound 990 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell73 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1020 (BitVec.ofNat 16 j.val) || caseFound 1020 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell74 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1021 (BitVec.ofNat 16 j.val) || caseFound 1021 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell75 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1910 (BitVec.ofNat 16 j.val) || caseFound 1910 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell76 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1918 (BitVec.ofNat 16 j.val) || caseFound 1918 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell77 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1968 (BitVec.ofNat 16 j.val) || caseFound 1968 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell78 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1969 (BitVec.ofNat 16 j.val) || caseFound 1969 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell79 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1971 (BitVec.ofNat 16 j.val) || caseFound 1971 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell80 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1972 (BitVec.ofNat 16 j.val) || caseFound 1972 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell81 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1973 (BitVec.ofNat 16 j.val) || caseFound 1973 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell82 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1974 (BitVec.ofNat 16 j.val) || caseFound 1974 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell83 : ∀ j : Fin 27, passes fullDirs 65535 16 27 1980 (BitVec.ofNat 16 j.val) || caseFound 1980 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell84 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2032 (BitVec.ofNat 16 j.val) || caseFound 2032 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell85 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2033 (BitVec.ofNat 16 j.val) || caseFound 2033 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell86 : ∀ j : Fin 27, passes fullDirs 65535 16 27 2034 (BitVec.ofNat 16 j.val) || caseFound 2034 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell87 : ∀ j : Fin 27, passes fullDirs 65535 16 27 4080 (BitVec.ofNat 16 j.val) || caseFound 4080 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell88 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6014 (BitVec.ofNat 16 j.val) || caseFound 6014 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell89 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6030 (BitVec.ofNat 16 j.val) || caseFound 6030 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell90 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6040 (BitVec.ofNat 16 j.val) || caseFound 6040 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell91 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6042 (BitVec.ofNat 16 j.val) || caseFound 6042 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell92 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6076 (BitVec.ofNat 16 j.val) || caseFound 6076 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell93 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6632 (BitVec.ofNat 16 j.val) || caseFound 6632 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell94 : ∀ j : Fin 27, passes fullDirs 65535 16 27 6633 (BitVec.ofNat 16 j.val) || caseFound 6633 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell95 : ∀ j : Fin 27, passes fullDirs 65535 16 27 7128 (BitVec.ofNat 16 j.val) || caseFound 7128 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem firstCell96 : ∀ j : Fin 27, passes fullDirs 65535 16 27 15555 (BitVec.ofNat 16 j.val) || caseFound 15555 (BitVec.ofNat 16 j.val) := by decide +kernel
private theorem rootNum (m l : CutMask) (h : can m=true) : passes fullDirs 65535 16 27 m l || caseFound m l := by
  by_cases hi : (27 : CutMask)≤l
  · simp only [passes,Bool.or_eq_true,decide_eq_true_eq]
    exact Or.inl (Or.inl (Or.inr hi))
  have bound : l.toNat<27 := by change ¬27≤l.toNat at hi; omega
  let j : Fin 27 := ⟨l.toNat,bound⟩
  have eq : BitVec.ofNat 16 j.val=l := by simp [j]
  rw [←eq]
  have hk := canonKnown m h
  unfold rootPoss at hk
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at hk
  rcases hk with hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm|hm
  · subst m; exact firstCell0 j
  · subst m; exact firstCell1 j
  · subst m; exact firstCell2 j
  · subst m; exact firstCell3 j
  · subst m; exact firstCell4 j
  · subst m; exact firstCell5 j
  · subst m; exact firstCell6 j
  · subst m; exact firstCell7 j
  · subst m; exact firstCell8 j
  · subst m; exact firstCell9 j
  · subst m; exact firstCell10 j
  · subst m; exact firstCell11 j
  · subst m; exact firstCell12 j
  · subst m; exact firstCell13 j
  · subst m; exact firstCell14 j
  · subst m; exact firstCell15 j
  · subst m; exact firstCell16 j
  · subst m; exact firstCell17 j
  · subst m; exact firstCell18 j
  · subst m; exact firstCell19 j
  · subst m; exact firstCell20 j
  · subst m; exact firstCell21 j
  · subst m; exact firstCell22 j
  · subst m; exact firstCell23 j
  · subst m; exact firstCell24 j
  · subst m; exact firstCell25 j
  · subst m; exact firstCell26 j
  · subst m; exact firstCell27 j
  · subst m; exact firstCell28 j
  · subst m; exact firstCell29 j
  · subst m; exact firstCell30 j
  · subst m; exact firstCell31 j
  · subst m; exact firstCell32 j
  · subst m; exact firstCell33 j
  · subst m; exact firstCell34 j
  · subst m; exact firstCell35 j
  · subst m; exact firstCell36 j
  · subst m; exact firstCell37 j
  · subst m; exact firstCell38 j
  · subst m; exact firstCell39 j
  · subst m; exact firstCell40 j
  · subst m; exact firstCell41 j
  · subst m; exact firstCell42 j
  · subst m; exact firstCell43 j
  · subst m; exact firstCell44 j
  · subst m; exact firstCell45 j
  · subst m; exact firstCell46 j
  · subst m; exact firstCell47 j
  · subst m; exact firstCell48 j
  · subst m; exact firstCell49 j
  · subst m; exact firstCell50 j
  · subst m; exact firstCell51 j
  · subst m; exact firstCell52 j
  · subst m; exact firstCell53 j
  · subst m; exact firstCell54 j
  · subst m; exact firstCell55 j
  · subst m; exact firstCell56 j
  · subst m; exact firstCell57 j
  · subst m; exact firstCell58 j
  · subst m; exact firstCell59 j
  · subst m; exact firstCell60 j
  · subst m; exact firstCell61 j
  · subst m; exact firstCell62 j
  · subst m; exact firstCell63 j
  · subst m; exact firstCell64 j
  · subst m; exact firstCell65 j
  · subst m; exact firstCell66 j
  · subst m; exact firstCell67 j
  · subst m; exact firstCell68 j
  · subst m; exact firstCell69 j
  · subst m; exact firstCell70 j
  · subst m; exact firstCell71 j
  · subst m; exact firstCell72 j
  · subst m; exact firstCell73 j
  · subst m; exact firstCell74 j
  · subst m; exact firstCell75 j
  · subst m; exact firstCell76 j
  · subst m; exact firstCell77 j
  · subst m; exact firstCell78 j
  · subst m; exact firstCell79 j
  · subst m; exact firstCell80 j
  · subst m; exact firstCell81 j
  · subst m; exact firstCell82 j
  · subst m; exact firstCell83 j
  · subst m; exact firstCell84 j
  · subst m; exact firstCell85 j
  · subst m; exact firstCell86 j
  · subst m; exact firstCell87 j
  · subst m; exact firstCell88 j
  · subst m; exact firstCell89 j
  · subst m; exact firstCell90 j
  · subst m; exact firstCell91 j
  · subst m; exact firstCell92 j
  · subst m; exact firstCell93 j
  · subst m; exact firstCell94 j
  · subst m; exact firstCell95 j
  · subst m; exact firstCell96 j
private theorem use0R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small0R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63)
  let bb := 16*(6-bvCount (m &&& 63))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 21)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 51)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 12)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 15)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 48)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 63)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked0R (m l : CutMask) : small0R m l=true := by
  unfold small0R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat0R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63)
  let bb := 16*(6-bvCount (m &&& 63))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 21)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 51)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 12)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 15)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 48)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 63)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_0_0 (m l : CutMask) : hardTest 0 false m l=true := by
  change flat0R m l=true
  unfold flat0R
  apply use0R
  exact checked0R m l
private theorem use0C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small0C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 42)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 204)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 3)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 240)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 16128)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked0C (m l : CutMask) : small0C m l=true := by
  unfold small0C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat0C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 22)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 41)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 42)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 204)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 3)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 240)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 16128)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 0)
  let v9 := 0-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_0_1 (m l : CutMask) : hardTest 0 true m l=true := by
  change flat0C m l=true
  unfold flat0C
  apply use0C
  exact checked0C m l
private theorem use1R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small1R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 367)
  let bb := 16*(7-bvCount (m &&& 367))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 76)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 271)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 96)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 111)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 256)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked1R (m l : CutMask) : small1R m l=true := by
  unfold small1R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat1R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 367)
  let bb := 16*(7-bvCount (m &&& 367))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 42)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 76)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 271)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 96)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 111)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 256)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_1_0 (m l : CutMask) : hardTest 1 false m l=true := by
  change flat1R m l=true
  unfold flat1R
  apply use1R
  exact checked1R m l
private theorem use1C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small1C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 1164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 19)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 4336)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 6)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 28416)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 1)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked1C (m l : CutMask) : small1C m l=true := by
  unfold small1C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat1C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 262)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 105)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 1164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 19)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 4336)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 6)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 28416)
  let v8 := 6-u8
  let u9 := bvCount (m &&& 1)
  let v9 := 1-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_1_1 (m l : CutMask) : hardTest 1 true m l=true := by
  change flat1C m l=true
  unfold flat1C
  apply use1C
  exact checked1C m l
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
private theorem use2C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p11))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small2C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43138)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13104)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3852)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (12*(17-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9))
private theorem checked2C (m l : CutMask) : small2C m l=true := by
  unfold small2C bvCount t3 t5 t6
  bv_decide (config := {timeout := 180})
private def flat2C (m l : CutMask) : Bool :=
  let aa := 10*bvCount (m &&& 65535)
  let bb := 10*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37953)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43138)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13104)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3852)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 49920)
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
private theorem hard_2_1 (m l : CutMask) : hardTest 2 true m l=true := by
  change flat2C m l=true
  unfold flat2C
  apply use2C
  exact checked2C m l
private theorem use3R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small3R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64677)
  let bb := 16*(10-bvCount (m &&& 64677))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21509)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52356)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3077)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 165)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (17≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(17-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked3R (m l : CutMask) : small3R m l=true := by
  unfold small3R bvCount t4
  bv_decide (config := {timeout := 180})
private def flat3R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64677)
  let bb := 16*(10-bvCount (m &&& 64677))
  let u0 := bvCount (m &&& 26756)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21509)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52356)
  let v5 := 6-u5
  let u6 := bvCount (m &&& 3077)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 165)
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
private theorem hard_3_0 (m l : CutMask) : hardTest 3 false m l=true := by
  change flat3R m l=true
  unfold flat3R
  apply use3R
  exact checked3R m l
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
private theorem use4R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small4R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64673)
  let bb := 16*(9-bvCount (m &&& 64673))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3073)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 161)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked4R (m l : CutMask) : small4R m l=true := by
  unfold small4R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat4R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64673)
  let bb := 16*(9-bvCount (m &&& 64673))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43168)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12321)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3073)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 61600)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 161)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_4_0 (m l : CutMask) : hardTest 4 false m l=true := by
  change flat4R m l=true
  unfold flat4R
  apply use4R
  exact checked4R m l
private theorem use4C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p10 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small4C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49168)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 41216)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked4C (m l : CutMask) : small4C m l=true := by
  unfold small4C bvCount t3 t4 t5
  bv_decide (config := {timeout := 180})
private def flat4C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 37921)
  let v1 := 5-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21584)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49284)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49168)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 3850)
  let v7 := 6-u7
  let u8 := bvCount (m &&& 41216)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_4_1 (m l : CutMask) : hardTest 4 true m l=true := by
  change flat4C m l=true
  unfold flat4C
  apply use4C
  exact checked4C m l
private theorem use5R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small5R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64643)
  let bb := 16*(9-bvCount (m &&& 64643))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 131)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked5R (m l : CutMask) : small5R m l=true := by
  unfold small5R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat5R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 64643)
  let bb := 16*(9-bvCount (m &&& 64643))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 21505)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 43138)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 12291)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 52352)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 3075)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 131)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 64512)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_5_0 (m l : CutMask) : hardTest 5 false m l=true := by
  change flat5R m l=true
  unfold flat5R
  apply use5R
  exact checked5R m l
private theorem use5C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small5C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33536)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked5C (m l : CutMask) : small5C m l=true := by
  unfold small5C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat5C (m l : CutMask) : Bool :=
  let aa := 9*bvCount (m &&& 65535)
  let bb := 9*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26754)
  let v0 := 5-u0
  let u1 := bvCount (m &&& 37889)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 43010)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 21569)
  let v3 := 5-u3
  let u4 := bvCount (m &&& 49164)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 13088)
  let v5 := 5-u5
  let u6 := bvCount (m &&& 49200)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33536)
  let v8 := 3-u8
  let u9 := bvCount (m &&& 252)
  let v9 := 6-u9
  (l==0) || decide (15≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(15-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(15-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(15-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(15-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(15-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(15-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(15-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(15-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(15-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(15-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_5_1 (m l : CutMask) : hardTest 5 true m l=true := by
  change flat5C m l=true
  unfold flat5C
  apply use5C
  exact checked5C m l
private theorem use6R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small6R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 963)
  let bb := 16*(6-bvCount (m &&& 963))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 321)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 192)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 771)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked6R (m l : CutMask) : small6R m l=true := by
  unfold small6R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat6R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 963)
  let bb := 16*(6-bvCount (m &&& 963))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 321)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 192)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 771)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 195)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_6_0 (m l : CutMask) : hardTest 6 false m l=true := by
  change flat6R m l=true
  unfold flat6R
  apply use6R
  exact checked6R m l
private theorem use6C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small6C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 642)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 48)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 12336)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked6C (m l : CutMask) : small6C m l=true := by
  unfold small6C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat6C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 386)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 642)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 48)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 12336)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 49920)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_6_1 (m l : CutMask) : hardTest 6 true m l=true := by
  change flat6C m l=true
  unfold flat6C
  apply use6C
  exact checked6C m l
private theorem use7R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small7R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 965)
  let bb := 16*(6-bvCount (m &&& 965))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 769)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 197)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked7R (m l : CutMask) : small7R m l=true := by
  unfold small7R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat7R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 965)
  let bb := 16*(6-bvCount (m &&& 965))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 769)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 197)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_7_0 (m l : CutMask) : hardTest 7 false m l=true := by
  change flat7R m l=true
  unfold flat7R
  apply use7R
  exact checked7R m l
private theorem use7C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small7C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3076)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50432)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked7C (m l : CutMask) : small7C m l=true := by
  unfold small7C bvCount t3
  bv_decide (config := {timeout := 180})
private def flat7C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 388)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3076)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50432)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_7_1 (m l : CutMask) : hardTest 7 true m l=true := by
  change flat7C m l=true
  unfold flat7C
  apply use7C
  exact checked7C m l
private theorem use8R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small8R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 967)
  let bb := 16*(7-bvCount (m &&& 967))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 775)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 199)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked8R (m l : CutMask) : small8R m l=true := by
  unfold small8R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat8R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 967)
  let bb := 16*(7-bvCount (m &&& 967))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 325)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 642)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 771)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 775)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 192)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 199)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_8_0 (m l : CutMask) : hardTest 8 false m l=true := by
  change flat8R m l=true
  unfold flat8R
  apply use8R
  exact checked8R m l
private theorem use8C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small8C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12400)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50944)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked8C (m l : CutMask) : small8C m l=true := by
  unfold small8C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat8C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 390)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 650)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 321)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3084)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12400)
  let v6 := 5-u6
  let u7 := bvCount (m &&& 12)
  let v7 := 2-u7
  let u8 := bvCount (m &&& 50944)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_8_1 (m l : CutMask) : hardTest 8 true m l=true := by
  change flat8C m l=true
  unfold flat8C
  apply use8C
  exact checked8C m l
private theorem use9R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small9R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 980)
  let bb := 16*(6-bvCount (m &&& 980))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 772)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 212)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked9R (m l : CutMask) : small9R m l=true := by
  unfold small9R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat9R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 980)
  let bb := 16*(6-bvCount (m &&& 980))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 772)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 212)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_9_0 (m l : CutMask) : hardTest 9 false m l=true := by
  change flat9R m l=true
  unfold flat9R
  apply use9R
  exact checked9R m l
private theorem use9C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small9C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12352)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54272)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked9C (m l : CutMask) : small9C m l=true := by
  unfold small9C bvCount t3
  bv_decide (config := {timeout := 180})
private def flat9C (m l : CutMask) : Bool :=
  let aa := 6*bvCount (m &&& 65535)
  let bb := 6*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 576)
  let v1 := 2-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12352)
  let v6 := 3-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54272)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (10≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(10-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(10-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(10-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(10-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(10-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(10-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(10-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(10-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(10-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(10-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_9_1 (m l : CutMask) : hardTest 9 true m l=true := by
  change flat9C m l=true
  unfold flat9C
  apply use9C
  exact checked9C m l
private theorem use10R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small10R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 981)
  let bb := 16*(7-bvCount (m &&& 981))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 341)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 213)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked10R (m l : CutMask) : small10R m l=true := by
  unfold small10R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat10R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 981)
  let bb := 16*(7-bvCount (m &&& 981))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 341)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 640)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 196)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 773)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 213)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_10_0 (m l : CutMask) : hardTest 10 false m l=true := by
  change flat10R m l=true
  unfold flat10R
  apply use10R
  exact checked10R m l
private theorem use10C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small10C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 682)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54528)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked10C (m l : CutMask) : small10C m l=true := by
  unfold small10C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat10C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 577)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 682)
  let v2 := 5-u2
  let u3 := bvCount (m &&& 320)
  let v3 := 2-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 49)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12368)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 54528)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_10_1 (m l : CutMask) : hardTest 10 true m l=true := by
  change flat10C m l=true
  unfold flat10C
  apply use10C
  exact checked10C m l
private theorem use11R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small11R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 985)
  let bb := 16*(7-bvCount (m &&& 985))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 337)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 200)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 777)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 217)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked11R (m l : CutMask) : small11R m l=true := by
  unfold small11R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat11R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 985)
  let bb := 16*(7-bvCount (m &&& 985))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 337)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 785)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 200)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 777)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 217)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_11_0 (m l : CutMask) : hardTest 11 false m l=true := by
  change flat11R m l=true
  unfold flat11R
  apply use11R
  exact checked11R m l
private theorem use11C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small11C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 674)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 50)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12432)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 55552)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked11C (m l : CutMask) : small11C m l=true := by
  unfold small11C bvCount t3 t4 t6
  bv_decide (config := {timeout := 180})
private def flat11C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 585)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 674)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3140)
  let v4 := 4-u4
  let u5 := bvCount (m &&& 50)
  let v5 := 3-u5
  let u6 := bvCount (m &&& 12432)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 55552)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_11_1 (m l : CutMask) : hardTest 11 true m l=true := by
  change flat11C m l=true
  unfold flat11C
  apply use11C
  exact checked11C m l
private theorem use12R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small12R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 988)
  let bb := 16*(7-bvCount (m &&& 988))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 204)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 780)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 220)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked12R (m l : CutMask) : small12R m l=true := by
  unfold small12R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat12R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 988)
  let bb := 16*(7-bvCount (m &&& 988))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 340)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 648)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 784)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 204)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 780)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 208)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 220)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 768)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_12_0 (m l : CutMask) : hardTest 12 false m l=true := by
  change flat12R m l=true
  unfold flat12R
  apply use12R
  exact checked12R m l
private theorem use12C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p12 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small12C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 12480)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 56320)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked12C (m l : CutMask) : small12C m l=true := by
  unfold small12C bvCount t3 t4 t6
  bv_decide (config := {timeout := 180})
private def flat12C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 404)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 584)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 680)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 324)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3136)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 12480)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 13)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 56320)
  let v8 := 5-u8
  let u9 := bvCount (m &&& 3)
  let v9 := 2-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_12_1 (m l : CutMask) : hardTest 12 true m l=true := by
  change flat12C m l=true
  unfold flat12C
  apply use12C
  exact checked12C m l
private theorem use13R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small13R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63617)
  let bb := 16*(7-bvCount (m &&& 63617))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 20481)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 43136)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 12289)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51328)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 2049)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 129)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 63488)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked13R (m l : CutMask) : small13R m l=true := by
  unfold small13R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat13R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 63617)
  let bb := 16*(7-bvCount (m &&& 63617))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 20481)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 43136)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 12289)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 51328)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 2049)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 61568)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 129)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 63488)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_13_0 (m l : CutMask) : hardTest 13 false m l=true := by
  change flat13R m l=true
  unfold flat13R
  apply use13R
  exact checked13R m l
private theorem use13C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small13C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 40962)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21568)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 49156)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 12832)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 32784)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33024)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 248)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked13C (m l : CutMask) : small13C m l=true := by
  unfold small13C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat13C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 26752)
  let v0 := 4-u0
  let u1 := bvCount (m &&& 36865)
  let v1 := 3-u1
  let u2 := bvCount (m &&& 40962)
  let v2 := 3-u2
  let u3 := bvCount (m &&& 21568)
  let v3 := 4-u3
  let u4 := bvCount (m &&& 49156)
  let v4 := 3-u4
  let u5 := bvCount (m &&& 12832)
  let v5 := 4-u5
  let u6 := bvCount (m &&& 32784)
  let v6 := 2-u6
  let u7 := bvCount (m &&& 3848)
  let v7 := 5-u7
  let u8 := bvCount (m &&& 33024)
  let v8 := 2-u8
  let u9 := bvCount (m &&& 248)
  let v9 := 5-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_13_1 (m l : CutMask) : hardTest 13 true m l=true := by
  change flat13C m l=true
  unfold flat13C
  apply use13C
  exact checked13C m l
private theorem use14R (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p6 || p7))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small14R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 1969)
  let bb := 16*(7-bvCount (m &&& 1969))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 1297)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 672)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 817)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 1152)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 1793)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 176)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 177)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 1792)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9))
private theorem checked14R (m l : CutMask) : small14R m l=true := by
  unfold small14R bvCount t3
  bv_decide (config := {timeout := 180})
private def flat14R (m l : CutMask) : Bool :=
  let aa := 16*bvCount (m &&& 1969)
  let bb := 16*(7-bvCount (m &&& 1969))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 1297)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 672)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 817)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 1152)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 1793)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 176)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 177)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 1792)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_14_0 (m l : CutMask) : hardTest 14 false m l=true := by
  change flat14R m l=true
  unfold flat14R
  apply use14R
  exact checked14R m l
private theorem use14C (a b p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Bool) (h : (a || b || (p8 || p9))=true) : (a || b || ((p0 || p1) || (p2 || p3) || (p4 || p5) || (p6 || p7) || (p8 || p9) || (p10 || p11) || (p12 || p13) || (p14 || p15) || (p16 || p17) || (p18 || p19)))=true := by bv_decide
private def small14C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 2594)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 336)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3268)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 288)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 28688)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 11)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 45312)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 7)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9))
private theorem checked14C (m l : CutMask) : small14C m l=true := by
  unfold small14C bvCount t4
  bv_decide (config := {timeout := 180})
private def flat14C (m l : CutMask) : Bool :=
  let aa := 7*bvCount (m &&& 65535)
  let bb := 7*(16-bvCount (m &&& 65535))
  let u0 := bvCount (m &&& 400)
  let v0 := 3-u0
  let u1 := bvCount (m &&& 1569)
  let v1 := 4-u1
  let u2 := bvCount (m &&& 2594)
  let v2 := 4-u2
  let u3 := bvCount (m &&& 336)
  let v3 := 3-u3
  let u4 := bvCount (m &&& 3268)
  let v4 := 5-u4
  let u5 := bvCount (m &&& 288)
  let v5 := 2-u5
  let u6 := bvCount (m &&& 28688)
  let v6 := 4-u6
  let u7 := bvCount (m &&& 11)
  let v7 := 3-u7
  let u8 := bvCount (m &&& 45312)
  let v8 := 4-u8
  let u9 := bvCount (m &&& 7)
  let v9 := 3-u9
  (l==0) || decide (12≤l) || ((decide (2*l+aa < t0 u0+t0 u1+t0 u2+t0 u3+t0 u4+t0 u5+t0 u6+t0 u7+t0 u8+t0 u9) || decide (2*(12-l)+bb < t0 v0+t0 v1+t0 v2+t0 v3+t0 v4+t0 v5+t0 v6+t0 v7+t0 v8+t0 v9)) ||
  (decide (4*l+aa < t1 u0+t1 u1+t1 u2+t1 u3+t1 u4+t1 u5+t1 u6+t1 u7+t1 u8+t1 u9) || decide (4*(12-l)+bb < t1 v0+t1 v1+t1 v2+t1 v3+t1 v4+t1 v5+t1 v6+t1 v7+t1 v8+t1 v9)) ||
  (decide (6*l+aa < t2 u0+t2 u1+t2 u2+t2 u3+t2 u4+t2 u5+t2 u6+t2 u7+t2 u8+t2 u9) || decide (6*(12-l)+bb < t2 v0+t2 v1+t2 v2+t2 v3+t2 v4+t2 v5+t2 v6+t2 v7+t2 v8+t2 v9)) ||
  (decide (8*l+aa < t3 u0+t3 u1+t3 u2+t3 u3+t3 u4+t3 u5+t3 u6+t3 u7+t3 u8+t3 u9) || decide (8*(12-l)+bb < t3 v0+t3 v1+t3 v2+t3 v3+t3 v4+t3 v5+t3 v6+t3 v7+t3 v8+t3 v9)) ||
  (decide (10*l+aa < t4 u0+t4 u1+t4 u2+t4 u3+t4 u4+t4 u5+t4 u6+t4 u7+t4 u8+t4 u9) || decide (10*(12-l)+bb < t4 v0+t4 v1+t4 v2+t4 v3+t4 v4+t4 v5+t4 v6+t4 v7+t4 v8+t4 v9)) ||
  (decide (12*l+aa < t5 u0+t5 u1+t5 u2+t5 u3+t5 u4+t5 u5+t5 u6+t5 u7+t5 u8+t5 u9) || decide (12*(12-l)+bb < t5 v0+t5 v1+t5 v2+t5 v3+t5 v4+t5 v5+t5 v6+t5 v7+t5 v8+t5 v9)) ||
  (decide (18*l+aa < t6 u0+t6 u1+t6 u2+t6 u3+t6 u4+t6 u5+t6 u6+t6 u7+t6 u8+t6 u9) || decide (18*(12-l)+bb < t6 v0+t6 v1+t6 v2+t6 v3+t6 v4+t6 v5+t6 v6+t6 v7+t6 v8+t6 v9)) ||
  (decide (24*l+aa < t7 u0+t7 u1+t7 u2+t7 u3+t7 u4+t7 u5+t7 u6+t7 u7+t7 u8+t7 u9) || decide (24*(12-l)+bb < t7 v0+t7 v1+t7 v2+t7 v3+t7 v4+t7 v5+t7 v6+t7 v7+t7 v8+t7 v9)) ||
  (decide (32*l+aa < t8 u0+t8 u1+t8 u2+t8 u3+t8 u4+t8 u5+t8 u6+t8 u7+t8 u8+t8 u9) || decide (32*(12-l)+bb < t8 v0+t8 v1+t8 v2+t8 v3+t8 v4+t8 v5+t8 v6+t8 v7+t8 v8+t8 v9)) ||
  (decide (64*l+aa < t9 u0+t9 u1+t9 u2+t9 u3+t9 u4+t9 u5+t9 u6+t9 u7+t9 u8+t9 u9) || decide (64*(12-l)+bb < t9 v0+t9 v1+t9 v2+t9 v3+t9 v4+t9 v5+t9 v6+t9 v7+t9 v8+t9 v9)))
private theorem hard_14_1 (m l : CutMask) : hardTest 14 true m l=true := by
  change flat14C m l=true
  unfold flat14C
  apply use14C
  exact checked14C m l
private theorem allHard : ∀ t col m l, hardTest t col m l=true := by
  intro t col
  fin_cases t <;> cases col
  · exact hard_0_0
  · exact hard_0_1
  · exact hard_1_0
  · exact hard_1_1
  · exact hard_2_0
  · exact hard_2_1
  · exact hard_3_0
  · exact hard_3_1
  · exact hard_4_0
  · exact hard_4_1
  · exact hard_5_0
  · exact hard_5_1
  · exact hard_6_0
  · exact hard_6_1
  · exact hard_7_0
  · exact hard_7_1
  · exact hard_8_0
  · exact hard_8_1
  · exact hard_9_0
  · exact hard_9_1
  · exact hard_10_0
  · exact hard_10_1
  · exact hard_11_0
  · exact hard_11_1
  · exact hard_12_0
  · exact hard_12_1
  · exact hard_13_0
  · exact hard_13_1
  · exact hard_14_0
  · exact hard_14_1
end ParityTree
