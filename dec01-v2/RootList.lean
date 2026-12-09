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
  · simp [passes,hi]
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
end ParityTree
