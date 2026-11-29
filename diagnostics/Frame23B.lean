import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_119.RawFrame
def boardBits := (1 <<< 4096)-1
def positive : List Nat := (List.range 12).map (fun i => boardBits ^^^ (boardBits / ((1 <<< (2^i))+1)))
def allMasks := (1 <<< 22)-1
def pick : Nat → (Nat → Nat → Nat) → Nat → List Nat → Nat
  | _,_,acc,[] => acc
  | m,f,acc,v::vs => pick (m/2) f (if m%2=1 then f acc v else acc) vs
def atMask (m : Nat) (vs : List Nat) := pick m (· ||| ·) 0 vs
def forceMask (m : Nat) (vs : List Nat) := pick m (· &&& ·) boardBits vs
def raw : List Nat :=
  let positions := List.range 4
  positions.map (fun i => boardBits ^^^ atMask (7 <<< (3*i)) positive) ++
  (List.range 3).flatMap (fun h => positions.flatMap (fun i => (List.range i).map (fun j =>
    forceMask ((1 <<< (3*i+h)) ||| (1 <<< (3*j+h))) positive)))
def encode (xs : List Nat) := xs.foldl (fun w x => w ||| (1 <<< x)) 0
def anc (g : Nat) := boardBits ^^^ atMask (allMasks ^^^ g) raw
def maskAt (x : Nat) := raw.foldr (fun a acc => (if a.testBit x then 1 else 0) + 2 * acc) 0
def parities (m : Nat) := pick m (· ^^^ ·) 0 positive
def orthogonal (origin : Nat) (xs : List Nat) := xs.foldl
  (fun w x => w &&& (boardBits ^^^ parities (x ^^^ origin))) boardBits
def translate (v w : Nat) := ((List.range 12).zip positive).foldl (fun acc (i,p) =>
  if v.testBit i then
    ((acc &&& (boardBits ^^^ p)) <<< (2^i)) ||| ((acc &&& p) >>> (2^i))
  else acc) w
def span (vs : List Nat) := vs.foldl (fun w v => w ||| translate v w) 1
def entries : List (Nat × Nat) := [(84,8),(98,8),(140,8),(161,8),(266,8),(273,8),(289,262152),(290,262152),(291,262152),(298,262152),(305,262152),(354,262152),(417,262152),(652,256),(778,256),(802,262144),(810,262400),(1164,32768),(1185,32768),(1313,262144),(1441,294912),(1676,33024),(2146,1048576),(2209,1048576),(2314,2097152),(2321,2097152),(2337,3407872),(2338,3407872),(2339,3407872),(2346,3407872),(2353,3407872),(2402,3407872),(2465,3407872),(2826,2097408),(2850,3407872),(2858,3408128),(3233,1081344),(3361,3407872),(3489,3440640)]
def privateRows : List (List Nat) := [[672,784,1120,1288,2128,2184],[644,770,1092,1281,2114,2177],[532,546,1036,1057,2058,2065],[84,98,140,161,266,273],[1289,2185],[1121,2129],[1100,2122],[673,785],[652,778],[596,610],[786,2130],[674,2186],[660,2193],[1122,1290],[1108,1297],[1164,1185],[676,1124],[788,1292],[802,1313],[2132,2188],[2146,2209],[2314,2321]]
def privateNormals := privateRows.map (fun xs => orthogonal (xs.headD 0) xs)
def tailOK (g p : Nat) (site roots seeds : List Nat) : Bool :=
  (encode seeds == anc g) &&
  (span site == orthogonal p seeds) &&
  (span roots == forceMask (allMasks ^^^ (753399 ||| g)) privateNormals)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem boardFrame : encode (entries.map Prod.fst) = (boardBits ^^^ atMask 753399 raw) ∧ entries.all (fun (x,b) => maskAt x == b) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem privateFrame : privateRows.zipIdx.all (fun (xs,i) => encode xs == anc (1 <<< i)) = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail0 : tailOK 8 79 [7,56,73,146,283,512,1024,2048] [7,56,219,283,585,1097,2048] [84,98,140,161,266,273] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail1 : tailOK 256 652 [1,6,8,16,32,64,130,258,512,1024,2048] [7,56,219,283,585,1097,2048] [652,778] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail2 : tailOK 32768 1164 [2,5,9,16,33,64,128,256,512,1024,2048] [7,56,219,283,585,1097,2048] [1164,1185] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail3 : tailOK 262144 802 [3,4,8,16,32,64,128,256,513,1025,2048] [7,56,73,146,283,512,1024,2048] [802,1313] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail4 : tailOK 1048576 2146 [3,4,8,16,32,65,129,256,512,1024,2048] [7,56,219,283,585,1097,2048] [2146,2209] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail5 : tailOK 2097152 2314 [3,4,9,17,32,64,128,256,512,1024,2048] [7,56,219,283,585,1097,2048] [2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail6 : tailOK 264 79 [7,56,73,146,283,1024,2048] [7,27,35,192,256,585,1097,2048] [84,98,140,161,266,273,652,778] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail7 : tailOK 32776 79 [7,56,73,146,283,512,2048] [7,24,32,195,259,585,1097,2048] [84,98,140,161,266,273,1164,1185] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail8 : tailOK 262400 644 [7,16,64,131,259,513,1025,2048] [7,56,73,146,283,512,1024,2048] [652,778,802,810,1313] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail9 : tailOK 294912 527 [7,11,16,35,64,514,1026,2048] [7,56,73,146,283,512,1024,2048] [802,1164,1185,1313,1441] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail10 : tailOK 1048832 591 [7,16,40,73,130,267,520,1024,2056] [7,56,219,283,585,1097,2048] [652,778,2146,2209] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail11 : tailOK 1310720 802 [3,4,8,16,32,448,577,1153,2240] [7,56,73,146,283,512,1024,2048] [802,1313,2146,2209] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail12 : tailOK 2129920 1164 [7,9,49,64,146,274,512,1042,2066] [7,56,219,283,585,1097,2048] [1164,1185,2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail13 : tailOK 2359296 802 [3,4,56,64,128,256,521,1041,2072] [7,56,73,146,283,512,1024,2048] [802,1313,2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail14 : tailOK 3145728 2146 [3,4,56,73,145,280,512,1024,2048] [7,56,219,283,585,1097,2048] [2146,2209,2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail15 : tailOK 33032 79 [7,56,73,146,283,2048] [3,4,24,32,192,256,585,1097,2048] [84,98,140,161,266,273,652,778,1164,1185,1676] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail16 : tailOK 1310976 583 [7,16,448,577,1154,2243] [7,56,73,146,283,512,1024,2048] [652,778,802,810,1313,2146,2209] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail17 : tailOK 2392064 527 [7,56,64,521,1042,2075] [7,56,73,146,283,512,1024,2048] [802,1164,1185,1313,1441,2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail18 : tailOK 3145736 79 [7,56,73,146,283,512,1024] [7,16,40,64,139,267,521,1033,2048] [84,98,140,161,266,273,2146,2209,2314,2321] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail19 : tailOK 295176 0 [2048] [3,4,24,32,73,137,256,512,1024,2048] [84,98,140,161,266,273,289,290,291,298,305,354,417,652,778,802,810,1164,1185,1313,1441,1676] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail20 : tailOK 3145992 79 [7,56,73,146,283,1024] [7,11,16,35,64,128,256,514,1026,2048] [84,98,140,161,266,273,652,778,2146,2209,2314,2321,2826] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail21 : tailOK 3178504 79 [7,56,73,146,283,512] [7,8,16,32,64,131,259,513,1025,2048] [84,98,140,161,266,273,1164,1185,2146,2209,2314,2321,3233] = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tail22 : tailOK 3178760 79 [7,56,73,146,283] [3,4,8,16,32,64,128,256,513,1025,2048] [84,98,140,161,266,273,652,778,1164,1185,1676,2146,2209,2314,2321,2826,3233] = true := by decide +kernel
end PEqualNP.Outside.L_pcx_119.RawFrame
