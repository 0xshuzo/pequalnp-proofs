import PEqualNP.Defs
namespace PEqualNP.Outside.Lpcx119Pivot
def raw : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]
def ref : List Nat := [672,644,532,84,1289,1121,1100,673,652,596,786,674,660,1122,1108,1164,676,788,802,2132,2146,2314]
def faults (x : Nat) := (List.range 22).filter (fun k =>
  let (m,edge) := raw.getD k (0,false)
  if edge then (x &&& m)==m else (x &&& m)==0)
def clear (m x : Nat) : Bool := (faults x).all (fun k => !m.testBit k)
def phase (φ : Nat → Bool) (m : Nat) : Prop := ∀ x, clear m x = true →
  ∃ k ∈ faults x, φ (x ^^^ ref.getD k 0) = false
def pick : List (Nat × Bool) → Nat → Nat × Bool
  | [],_ => (0,false)
  | v::s,n =>
    let q := pick s (n/2)
    if n%2=1 then (v.1 ^^^ q.1, v.2 ^^ q.2) else q

theorem pick_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (n : Nat)
    (ok : ∀ v∈st, φ v.1 = v.2) : φ (pick st n).1 = (pick st n).2 := by
  induction st generalizing n with
  | nil => exact zero
  | cons v st ih =>
    have h := ih (n/2) (fun u hu => ok u (by simp [hu]))
    have hv := ok v (by simp)
    by_cases b : n%2=1 <;> simp [pick,b,lin,h,hv]

def localCheck (st : List (Nat × Bool)) (w d : Nat) (b : Bool) (c : Nat) :=
  let q := pick st (c/2)
  if c%2=1 then q == (w,true) else q == (w ^^^ d,b)

theorem local_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1 = v.2)
    {w d c : Nat} {b : Bool} (hw : φ w=false) (hc : localCheck st w d b c = true) : φ d=b := by
  have eq := pick_sound φ lin zero st (c/2) ok
  unfold localCheck at hc
  dsimp only at hc
  split at hc
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simp [hw] at eq
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simpa [lin,hw] using eq

inductive T where
  | close (cs : List Nat)
  | step (x d : Nat) (b : Bool) (cs : List Nat) (next : T)
  | fork (d : Nat) (off onBranch : T)

def run (m : Nat) : T → List (Nat × Bool) → Bool
  | .close cs, st =>
    cs.any (fun c => pick st c == (0,true)) ||
    (List.range 12).all (fun i => cs.any (fun c => pick st c == (2^i,false)))
  | .step x d b cs next,st =>
    clear m x && (faults x).all (fun k => cs.any (localCheck st (x ^^^ ref.getD k 0) d b)) &&
      run m next ((d,b)::st)
  | .fork d a b, st => run m a ((d,false)::st) && run m b ((d,true)::st)

theorem sound (m : Nat) (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (nonzero : ∃ i<12, φ (2^i)=true) (valid : phase φ m)
    (tr : T) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1=v.2)
    (h : run m tr st=true) : False := by
  induction tr generalizing st with
  | close cs =>
    simp only [run,Bool.or_eq_true] at h
    rcases h with hc | hu
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hc
      have p := beq_iff_eq.mp hc
      have eq := pick_sound φ lin zero st c ok
      rw [p] at eq
      simp [zero] at eq
    · obtain ⟨i,hi,ht⟩ := nonzero
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hu i (List.mem_range.mpr hi))
      have eq := pick_sound φ lin zero st c ok
      rw [beq_iff_eq.mp hc] at eq
      simp [ht] at eq
  | step x d b cs next ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨k,hk,w⟩ := valid x h.1.1
    obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 k hk)
    have hd := local_sound φ lin zero st ok w hc
    apply ih ((d,b)::st) _ h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact hd
    · exact ok _ old
  | fork d a b ia ib =>
    simp only [run,Bool.and_eq_true] at h
    cases eq : φ d with
    | false =>
      apply ia ((d,false)::st) _ h.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old
    | true =>
      apply ib ((d,true)::st) _ h.2
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old

def tree0 : T := (.step 1185 45 false [0] (.step 1297 325 false [0] (.step 1313 1539 false [0] (.step 2193 2565 false [0] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 1169 6 false [2,4,16] (.step 1329 11 false [36,194] (.step 1441 67 false [80,388] (.step 3233 515 false [160,584] (.step 1172 3 false [32,64,256] (.step 1173 1 false [66,130,514] (.close [1,3,35,516,6,292,136,1064,10,80,2096,18])))))))))))))
theorem actual0 : run 733183 tree0 [] = true := by decide +kernel
def tree1 : T := (.step 1185 45 false [0] (.step 1297 325 false [0] (.step 1313 1539 false [0] (.step 2186 2565 false [8] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [8,32,64] (.step 930 67 false [8,66] (.step 1329 11 false [72,388] (.step 2210 3 false [32,72] (.step 2211 1 false [66,146] (.step 2722 512 false [132,292] (.close [1,2,517,38,6,72,2088,293,12,144,1072,20])))))))))))))
theorem actual1 : run 735231 tree1 [] = true := by decide +kernel
def tree2 : T := (.step 1185 45 false [0] (.step 1297 325 false [0] (.step 1313 1539 false [0] (.step 2122 2565 false [2] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [8,32,64] (.step 1329 11 false [36,194] (.step 1441 67 false [80,388] (.step 3233 515 false [160,584] (.step 2338 3 false [144,528,1040] (.step 2339 1 false [290,1058,2082] (.close [1,3,35,516,6,292,136,1064,10,80,2096,18])))))))))))))
theorem actual2 : run 737215 tree2 [] = true := by decide +kernel
def tree3 : T := (.step 1185 45 false [0] (.step 1297 325 false [0] (.step 1313 1539 false [0] (.step 2129 2590 false [10] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [10,32,64] (.step 1329 11 false [36,194] (.step 1441 67 false [80,388] (.step 3233 515 false [160,600] (.step 2338 3 false [176,528,1040] (.step 1109 1 false [0,2114] (.close [1,3,35,516,6,356,136,1064,10,80,2096,18])))))))))))))
theorem actual3 : run 737247 tree3 [] = true := by decide +kernel
def tree4 : T := (.step 1185 45 false [0] (.step 1290 325 false [2] (.step 1313 1539 false [0] (.step 2186 2565 false [8] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 1162 6 false [0,68,80] (.step 930 67 false [8,66] (.step 1314 3 false [64,132] (.step 1315 1 false [130,266] (.step 1322 8 false [260,532] (.step 1826 512 false [520,1064] (.close [1,2,4,521,74,2090,12,44,297,144,1072,24])))))))))))))
theorem actual4 : run 743423 tree4 [] = true := by decide +kernel
def tree5 : T := (.step 1185 45 false [0] (.step 1290 325 false [2] (.step 1313 1539 false [0] (.step 2130 2565 false [4] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [8,32,64] (.step 818 11 false [4,130] (.step 1314 3 false [64,132] (.step 1315 1 false [130,266] (.step 1378 64 false [260,532] (.step 1826 512 false [520,1064] (.close [1,2,4,521,138,1066,12,44,297,80,2096,24])))))))))))))
theorem actual5 : run 744447 tree5 [] = true := by decide +kernel
def tree6 : T := (.step 1185 45 false [0] (.step 1290 325 false [2] (.step 1313 1539 false [0] (.step 2122 2565 false [2] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [8,32,64] (.step 1314 3 false [32,66] (.step 1102 1 false [2,256] (.step 1130 8 false [0,516] (.step 1228 64 false [0,72] (.step 1826 512 false [528,1072] (.close [1,2,4,8,529,146,1074,84,2100,305,24,56])))))))))))))
theorem actual6 : run 745407 tree6 [] = true := by decide +kernel
def tree7 : T := (.step 1185 45 false [0] (.step 1290 325 false [2] (.step 1313 1539 false [0] (.step 2129 2590 false [10] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [10,32,64] (.step 1314 3 false [32,66] (.step 1123 1 false [0,2] (.step 1249 64 false [36,512] (.step 1322 8 false [264,536] (.step 1826 512 false [528,1072] (.close [1,2,4,8,529,82,2098,148,1076,369,24,56])))))))))))))
theorem actual7 : run 745439 tree7 [] = true := by decide +kernel
def tree8 : T := (.step 1185 45 false [0] (.step 1290 325 false [2] (.step 1313 1539 false [0] (.step 2185 2758 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [12,32,64] (.step 1314 3 false [32,66] (.step 1165 1 false [0,146] (.step 1193 8 false [512,804] (.step 1378 64 false [264,536] (.step 1826 512 false [528,1072] (.close [1,2,4,8,529,146,1074,84,2100,433,24,56])))))))))))))
theorem actual8 : run 745455 tree8 [] = true := by decide +kernel
def tree9 : T := (.step 778 390 false [0] (.step 1185 45 false [0] (.step 1313 1539 false [0] (.step 2130 2758 false [8] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [12,32,68] (.step 818 11 false [4,66] (.step 1441 67 false [80,404] (.step 2322 3 false [16,104] (.step 1676 512 false [0,258] (.step 2323 1 false [68,420] (.close [1,2,37,5,518,136,2216,422,12,80,1072,20])))))))))))))
theorem actual9 : run 752383 tree9 [] = true := by decide +kernel
def tree10 : T := (.step 785 432 false [0] (.step 1185 45 false [0] (.step 1313 1539 false [0] (.step 2130 2781 false [12] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [14,32,102] (.step 818 11 false [4,66] (.step 1441 67 false [80,284] (.step 2322 3 false [16,120] (.step 787 1 false [0,1026] (.step 1697 512 false [516,1024] (.close [1,2,517,38,6,136,3304,485,12,80,1072,20])))))))))))))
theorem actual10 : run 752511 tree10 [] = true := by decide +kernel
def tree11 : T := (.step 785 432 false [0] (.step 1185 45 false [0] (.step 1313 1539 false [0] (.step 2129 2590 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [10,32,102] (.step 1441 67 false [40,142] (.step 3233 515 false [80,172] (.step 2338 3 false [88,264,824] (.step 803 1 false [0,1586] (.step 817 8 false [64,3108] (.close [1,2,69,38,6,1061,520,360,12,144,3312,20])))))))))))))
theorem actual11 : run 753503 tree11 [] = true := by decide +kernel
def tree12 : T := (.step 785 432 false [0] (.step 1185 45 false [0] (.step 1313 1539 false [0] (.step 2185 2590 false [14] (.step 2209 195 false [0] (.step 2321 27 false [0] (.step 2337 6 false [10,32,102] (.step 1441 67 false [40,142] (.step 3233 515 false [80,172] (.step 2338 3 false [88,264,824] (.step 803 1 false [0,1586] (.step 817 8 false [64,3108] (.close [1,2,69,38,6,1061,520,360,12,144,3312,20])))))))))))))
theorem actual12 : run 753519 tree12 [] = true := by decide +kernel
def tree13 : T := (.step 770 390 false [0] (.step 1092 1728 false [0] (.step 1185 45 false [0] (.step 1281 195 false [12] (.step 2114 2565 false [2] (.step 2321 27 false [0] (.step 2337 6 false [4,16,72] (.step 1441 67 false [64,178] (.step 3233 515 false [84,128] (.step 2338 3 false [40,136,584] (.step 2339 1 false [82,274,1170] (.step 2346 8 false [164,548,2340] (.close [1,2,69,38,6,549,1288,168,12,272,2352,20])))))))))))))
theorem actual13 : run 753661 tree13 [] = true := by decide +kernel
def tree14 : T := (.step 784 432 false [0] (.step 1120 1728 false [0] (.step 1185 45 false [0] (.step 1288 216 false [12] (.step 1313 27 false [10] (.step 2128 2565 false [12] (.step 2337 6 false [2,16,88] (.step 1441 67 false [64,146] (.step 3233 515 false [76,128] (.step 2338 3 false [24,136,712] (.step 2339 1 false [50,274,1426] (.step 816 8 false [130,2596] (.close [1,2,133,38,6,549,1416,104,12,400,2864,20])))))))))))))
theorem actual14 : run 753662 tree14 [] = true := by decide +kernel
def tree15 : T := (.step 1185 45 false [0] (.step 1292 1560 false [0] (.step 1297 325 false [0] (.step 2129 2565 false [12] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 64 (.fork 517 (.fork 5 (.step 2145 3 false [0,338] (.step 1109 1 false [0,1058] (.step 1137 8 false [68,2048] (.close [32,1,2,164,69,6,552,2057,10,272,24,1116])))) (.step 1105 3 true [3,530] (.step 1300 0 true [261,547] (.close [1])))) (.step 1812 6 true [67,138] (.step 1105 3 true [2,531] (.step 2145 0 true [3,677] (.close [1]))))) (.step 1249 3 true [10,131] (.step 1300 5 false [64,139] (.step 2145 0 true [5,343] (.close [1])))))))))))
theorem actual15 : run 868319 tree15 [] = true := by decide +kernel
def tree16 : T := (.step 1185 45 false [0] (.step 1292 1560 false [0] (.step 1297 325 false [0] (.step 2185 2781 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 8 (.fork 517 (.fork 5 (.step 1293 1 false [2,256] (.step 2313 2 false [2,710] (.step 1364 64 false [520,1094] (.close [32,1,2,4,102,135,2088,521,12,464,24,1118])))) (.step 1161 3 true [3,162] (.step 1300 0 true [261,547] (.close [1])))) (.step 1812 6 true [67,138] (.step 1161 3 true [2,163] (.step 2313 0 true [3,709] (.close [1]))))) (.step 1193 3 true [131,170] (.step 1300 5 false [64,139] (.step 2217 0 true [41,971] (.close [1])))))))))))
theorem actual16 : run 868335 tree16 [] = true := by decide +kernel
def tree17 : T := (.step 1290 360 false [0] (.step 1292 1560 false [0] (.step 1297 45 false [4] (.step 2129 2565 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 517 (.fork 2 (.fork 64 (.fork 4 (.step 1300 1 false [552,1282] (.step 1137 8 false [82,512] (.close [288,1,2,4,38,519,8,2574,16,83,1140,154]))) (.step 1105 1 true [2,299] (.step 2145 0 true [19,1365] (.close [1])))) (.step 1361 1 true [534,643] (.step 1300 4 true [555,1282] (.step 2145 0 true [21,1363] (.close [1]))))) (.step 1109 1 false [0,75] (.step 1294 4 false [261,512] (.step 2145 0 true [13,683] (.close [1]))))) (.step 1812 6 true [70,163] (.step 1105 3 true [2,75] (.step 2145 0 true [3,341] (.close [1])))))))))))
theorem actual17 : run 892895 tree17 [] = true := by decide +kernel
def tree18 : T := (.step 1292 1560 false [0] (.step 1297 325 false [0] (.step 2129 2600 false [4] (.step 2193 45 false [2] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 69 (.fork 5 (.step 2145 3 false [0,362] (.step 1109 1 false [0,82] (.step 1137 8 false [36,128] (.step 1812 512 false [1040,2120] (.close [1056,1,2,4,2121,74,12,48,785,274,20,184]))))) (.step 1105 3 true [3,42] (.step 1300 0 true [261,531] (.close [1])))) (.step 916 6 true [10,67] (.step 1105 3 true [2,43] (.step 2145 0 true [3,725] (.close [1])))))))))))
theorem actual18 : run 896991 tree18 [] = true := by decide +kernel
def tree19 : T := (.step 1292 1560 false [0] (.step 1297 325 false [0] (.step 2129 2600 false [4] (.step 2130 45 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 2 (.fork 69 (.fork 13 (.fork 513 (.fork 4 (.step 1300 1 false [1026,2144] (.close [32,1,2,2148,5,774,264,106,11,1040,178,19])) (.step 1105 1 true [2,355] (.step 2145 0 true [67,5829] (.close [1])))) (.step 1812 4 true [514,1075] (.step 1105 1 true [2,355] (.step 2145 0 true [67,5829] (.close [1]))))) (.step 1308 4 true [259,538] (.step 1105 1 true [2,179] (.step 2145 0 true [35,2917] (.close [1]))))) (.step 1364 4 true [131,270] (.step 1105 1 true [2,91] (.step 2145 0 true [19,1461] (.close [1]))))) (.step 790 4 false [0,3] (.step 1105 1 false [2,47] (.step 2145 0 true [11,733] (.close [1])))))))))))
theorem actual19 : run 900063 tree19 [] = true := by decide +kernel
def tree20 : T := (.step 770 390 false [0] (.step 1092 1728 false [0] (.step 1185 45 false [0] (.step 1281 195 false [12] (.step 2114 2565 false [2] (.step 2321 27 false [0] (.fork 72 (.fork 520 (.fork 13 (.step 2305 6 false [2,544] (.step 1156 3 false [6,640] (.step 1157 1 false [14,1282] (.close [1,3,7,520,2344,76,300,14,46,152,1308,30])))) (.step 1153 6 false [3,320] (.step 2225 0 true [167,325] (.close [1])))) (.step 1668 11 true [3,162] (.step 2225 6 true [83,162] (.step 2305 0 true [5,1091] (.close [1]))))) (.step 1220 11 true [3,82] (.step 2225 6 true [43,82] (.step 2305 0 true [5,547] (.close [1])))))))))))
theorem actual20 : run 1011709 tree20 [] = true := by decide +kernel
def tree21 : T := (.step 778 390 false [0] (.step 1185 45 false [0] (.step 2129 3101 false [2] (.step 2186 1560 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 64 (.fork 515 (.fork 3 (.step 650 5 false [2,256] (.step 654 1 false [4,512] (.step 682 8 false [0,1032] (.close [32,1,2,2212,1029,6,168,73,10,336,24,796])))) (.step 2145 5 true [3,146] (.step 2210 0 true [69,387] (.close [1])))) (.step 1676 3 true [2,43] (.step 2145 5 true [3,146] (.step 2210 0 true [69,387] (.close [1]))))) (.step 906 3 true [138,203] (.step 2145 5 true [3,74] (.step 2210 0 true [37,195] (.close [1])))))))))))
theorem actual21 : run 1013471 tree21 [] = true := by decide +kernel
def tree22 : T := (.step 778 390 false [0] (.step 1185 45 false [0] (.step 2185 3078 false [4] (.step 2186 1539 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 512 (.fork 67 (.fork 5 (.step 2217 8 false [32,898] (.step 2313 3 false [0,260] (.step 654 1 false [2,1024] (.close [32,1,290,3,4,70,808,9,1036,144,18,2202])))) (.step 650 3 true [2,259] (.step 2210 0 true [67,389] (.close [1])))) (.step 906 3 true [275,402] (.step 2210 5 false [35,192] (.step 2313 0 true [5,263] (.close [1]))))) (.step 1676 3 true [3,18] (.step 2210 5 false [19,96] (.step 2313 0 true [5,135] (.close [1])))))))))))
theorem actual22 : run 1013487 tree22 [] = true := by decide +kernel
def tree23 : T := (.step 785 432 false [0] (.step 1185 45 false [0] (.step 2185 3101 false [6] (.step 2186 1560 false [6] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 512 (.fork 2 (.fork 1 (.step 1161 4 false [2,788] (.step 1193 8 false [512,1068] (.step 1417 64 false [152,3264] (.close [32,1,2,4,8,812,3277,1038,16,376,153,90])))) (.step 2210 4 true [39,194] (.step 2313 0 true [13,299] (.close [1])))) (.step 675 1 false [0,3] (.step 2210 4 false [39,194] (.step 2313 0 true [13,299] (.close [1]))))) (.step 1697 3 true [22,67] (.step 2210 5 false [19,96] (.step 2313 0 true [5,151] (.close [1])))))))))))
theorem actual23 : run 1013615 tree23 [] = true := by decide +kernel
def tree24 : T := (.step 785 432 false [0] (.step 1185 45 false [0] (.step 2130 2781 false [6] (.step 2185 1728 false [14] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 512 (.fork 5 (.step 2217 8 false [16,354] (.step 2313 3 false [0,212] (.step 787 1 false [0,1026] (.step 1417 64 false [132,3264] (.close [32,1,2,420,133,6,8,76,752,3281,18,1048]))))) (.step 1161 3 true [3,394] (.step 2322 0 true [19,181] (.close [1])))) (.step 1697 3 true [26,67] (.step 2313 5 true [3,106] (.step 2322 0 true [21,179] (.close [1])))))))))))
theorem actual24 : run 1014639 tree24 [] = true := by decide +kernel
def tree25 : T := (.step 1185 45 false [0] (.step 2129 3101 false [2] (.step 2130 1885 false [2] (.step 2185 413 false [4] (.step 2209 195 false [0] (.step 2321 27 false [0] (.fork 64 (.fork 517 (.fork 8 (.fork 5 (.step 2145 3 false [0,546] (.step 1165 1 false [0,322] (.close [32,1,162,3,484,5,8,74,2060,2000,20,918]))) (.step 1161 3 true [3,162] (.step 2162 0 true [75,3597] (.close [1])))) (.step 1193 3 true [515,594] (.step 2145 5 true [3,546] (.step 2322 0 true [69,1987] (.close [1]))))) (.step 2834 6 true [10,251] (.step 1161 3 true [2,83] (.step 2145 0 true [3,549] (.close [1]))))) (.step 1249 3 true [10,131] (.step 2145 5 true [3,138] (.step 2322 0 true [21,499] (.close [1])))))))))))
theorem actual25 : run 1014735 tree25 [] = true := by decide +kernel
def tree26 : T := (.step 546 54 false [0] (.step 1036 1560 false [0] (.step 1057 27 false [6] (.step 1290 325 false [10] (.step 2058 2565 false [4] (.step 2209 195 false [0] (.fork 576 (.fork 69 (.step 2081 6 false [2,272] (.step 1038 2 false [256,646] (.step 1058 1 false [14,1794] (.step 1066 8 false [30,3590] (.close [1,2,4,519,1592,12,2575,272,176,88,62,30]))))) (.step 1034 6 false [128,323] (.step 2449 0 true [101,151] (.close [1])))) (.step 1570 67 true [3,226] (.step 2081 6 false [3,272] (.step 2449 0 true [103,149] (.close [1])))))))))))
theorem actual26 : run 1036283 tree26 [] = true := by decide +kernel
def tree27 : T := (.step 1290 360 false [0] (.step 2122 3078 false [0] (.step 2185 238 false [6] (.step 2186 1582 false [4] (.step 2209 45 false [4] (.step 2321 27 false [0] (.fork 1 (.fork 66 (.fork 12 (.fork 6 (.step 2210 2 false [336,722] (.step 2722 512 false [674,1446] (.close [32,1,2,419,6,1447,168,108,14,688,18,2228]))) (.step 1098 2 true [3,82] (.step 2313 0 true [35,1029] (.close [1])))) (.step 2154 4 true [2,299] (.step 1098 2 true [2,83] (.step 2210 0 true [675,1445] (.close [1]))))) (.step 1354 2 true [258,279] (.step 2210 4 false [171,360] (.step 2313 0 true [21,519] (.close [1]))))) (.step 1102 2 false [0,11] (.step 2210 4 true [87,180] (.step 2313 0 true [13,263] (.close [1])))))))))))
theorem actual27 : run 1038255 tree27 [] = true := by decide +kernel
def tree28 : T := (.step 770 390 false [0] (.step 1092 1728 false [0] (.step 1281 195 false [6] (.step 2114 2565 false [2] (.step 2186 45 false [2] (.step 2321 27 false [0] (.fork 72 (.fork 13 (.step 2305 6 false [2,288] (.step 646 2 false [0,38] (.step 2178 1 false [130,206] (.step 2690 512 false [262,414] (.close [1,2,4,1543,568,12,271,144,2608,88,62,30]))))) (.step 642 6 false [0,19] (.step 2218 0 true [69,135] (.close [1])))) (.step 898 11 true [162,171] (.step 2218 6 true [34,67] (.step 2305 0 true [5,579] (.close [1])))))))))))
theorem actual28 : run 1046525 tree28 [] = true := by decide +kernel
def tree29 : T := (.step 546 54 false [0] (.step 770 390 false [0] (.step 1036 1560 false [0] (.step 1057 27 false [10] (.step 1092 195 false [6] (.step 2058 2565 false [4] (.fork 576 (.fork 69 (.step 2081 6 false [2,264] (.step 2082 3 false [6,530] (.step 2083 1 false [14,1062] (.step 2090 8 false [28,2124] (.close [1,2,261,6,2317,14,60,1168,112,824,152,28]))))) (.step 514 13 false [19,32] (.step 2370 0 true [7,277] (.close [1])))) (.step 1540 72 true [34,59] (.step 2090 13 false [3,264] (.step 2370 0 true [5,279] (.close [1])))))))))))
theorem actual29 : run 1048569 tree29 [] = true := by decide +kernel
def tree30 : T := (.step 770 390 false [0] (.step 1092 1728 false [0] (.step 1185 45 false [0] (.step 1281 195 false [12] (.step 2114 2565 false [2] (.step 2321 27 false [0] (.fork 72 (.fork 520 (.fork 13 (.step 2305 6 false [2,544] (.step 1156 3 false [6,640] (.step 1157 1 false [14,1282] (.close [1,3,7,520,2344,76,300,14,46,152,1308,30])))) (.step 1153 6 false [3,320] (.step 1196 0 true [261,647] (.close [1])))) (.step 1668 11 true [3,162] (.step 1196 6 true [130,323] (.step 2305 0 true [5,1091] (.close [1]))))) (.step 1220 11 true [3,82] (.step 1196 6 true [66,163] (.step 2305 0 true [5,547] (.close [1])))))))))))
theorem actual30 : run 1998845 tree30 [] = true := by decide +kernel
def tree31 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1124 1539 false [12] (.step 2186 2565 false [40] (.fork 513 (.fork 2 (.step 138 4 false [130,324] (.step 116 9 false [264,642] (.step 162 1 false [16,1800] (.step 226 64 false [34,3602] (.close [1,2,34,6,8,104,267,2572,16,176,1555,532]))))) (.step 100 4 true [199,258] (.step 678 0 true [3,5] (.close [1])))) (.step 102 4 false [99,128] (.step 138 2 false [130,327] (.step 3345 0 true [93,171] (.close [1])))))))))))
theorem actual31 : run 2013175 tree31 [] = true := by decide +kernel
def tree32 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1092 1539 false [12] (.step 2114 2565 false [24] (.fork 513 (.fork 4 (.step 100 2 false [196,258] (.step 116 9 false [264,644] (.step 132 1 false [16,514] (.step 196 64 false [34,1030] (.close [1,2,34,6,8,168,1547,524,16,112,275,2580]))))) (.step 66 9 true [66,199] (.step 2307 0 true [3,469] (.close [1])))) (.step 70 9 false [32,99] (.step 102 4 false [197,256] (.step 2818 0 true [13,475] (.close [1])))))))))))
theorem actual32 : run 2031605 tree32 [] = true := by decide +kernel
def tree33 : T := (.step 770 390 false [0] (.step 784 54 false [2] (.step 1092 1728 false [0] (.step 1281 195 false [10] (.step 1288 27 false [30] (.step 2114 2565 false [4] (.fork 4 (.step 2312 2 false [0,206] (.step 2320 1 false [16,396] (.step 2328 8 false [34,794] (.step 896 64 false [1156,1730] (.step 1792 512 false [2824,3972] (.close [32,1,2,4,8,105,2346,1196,16,793,282,156])))))) (.step 640 9 true [3,74] (.step 2307 0 true [3,269] (.close [1]))))))))))
theorem actual33 : run 2097148 tree33 [] = true := by decide +kernel
def tree34 : T := (.step 98 54 false [0] (.step 140 216 false [0] (.step 161 27 false [6] (.step 266 325 false [2] (.step 1036 1539 false [4] (.step 2058 2565 false [8] (.fork 576 (.step 10 69 false [32,34] (.step 12 6 false [66,70] (.step 14 2 false [134,142] (.step 20 1 false [14,30] (.step 28 8 false [30,62] (.close [1,2,4,519,12,2575,272,112,184,1560,62,30])))))) (.step 196 72 false [3,64] (.step 1540 0 true [87,213] (.close [1]))))))))))
theorem actual34 : run 4194289 tree34 [] = true := by decide +kernel
end PEqualNP.Outside.Lpcx119Pivot
