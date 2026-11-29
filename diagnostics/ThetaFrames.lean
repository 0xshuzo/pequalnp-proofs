import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.ThetaFrames
abbrev F := Bool × Nat × Nat
def packed (a : Nat) (i : Nat) := (a >>> (5*i)) % 32
def rows : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def edge (o : Bool) (r c : Nat) : Bool :=
  if o then ((rows[c]?).getD 0).testBit r else ((rows[r]?).getD 0).testBit c
def pattern (i j : Nat) : Bool :=
  (i == 0 && j != 0) || (i != 0 && (j == 0 || i == j))
def shape (f : F) : Bool :=
  let r := packed f.2.1
  let c := packed f.2.2
  let five := List.range 5
  five.all (fun i => r i < 20 && c i < 20 &&
    five.all (fun j => (i == j || (r i != r j && c i != c j)) &&
      (edge f.1 (r i) (c j) == pattern i j))) &&
    (List.range 20).all (fun s => five.any (fun i => r i == s) ||
      (five.filter (fun j => edge f.1 s (c j))).length ≤ 1)
def group0 : List F := [(true,9668646,10721314),(true,10751046,10525891),(true,12915750,7673893),(true,16163046,10683624),(true,14983334,7668937),(false,11803713,19142695),(false,11803716,11668775),(false,11867232,7902218),(false,11867233,19072266),(false,11867236,11833450)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good0 : group0.all shape = true := by decide +kernel
def group1 : List F := [(true,19245286,1255659),(false,12886112,17996808),(false,12886116,11833448),(true,18230534,10721324),(true,19312934,1252685),(false,13968448,562409),(false,13968449,19079209),(false,14032032,564396),(false,14032033,19142700),(false,14032036,9800844)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good1 : group1.all shape = true := by decide +kernel
def group2 : List F := [(false,11803726,10926695),(false,12886126,20395336),(false,13968462,13974121),(false,14032046,14268748),(true,16198694,10721327),(false,16133312,564395),(false,16133313,1329355),(true,9668640,13635042),(true,12915744,13730277),(true,13997120,14123110)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good2 : group2.all shape = true := by decide +kernel
def group3 : List F := [(true,15080544,16154727),(true,16163040,16157704),(true,14983328,16157705),(true,18327840,495018),(true,19245280,14126091),(true,18230528,441452),(false,16133326,15313323),(false,11803728,17281095),(false,11867248,17281098),(false,12886128,13122632)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good3 : group3.all shape = true := by decide +kernel
def group4 : List F := [(false,13968464,13090889),(false,16133328,16138315),(true,18254886,10689585),(false,18260160,17833133),(false,18260161,1646797),(false,18260164,3445101),(false,18322496,17831137),(false,18322500,3510561),(true,18254880,429553),(false,18322510,14101089)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good4 : group4.all shape = true := by decide +kernel
def group5 : List F := [(true,9668656,9814562),(true,10751056,11847171),(true,12915760,17147429),(true,13997136,18195974),(true,15080560,9973287),(true,16163056,17343848),(true,18327856,18361642),(true,18230544,18361644),(false,18260176,17185869),(true,19312944,12108077)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good5 : group5.all shape = true := by decide +kernel
def group6 : List F := [(false,18322512,17281089),(true,16198704,17083951),(false,19074112,17989858),(false,19074113,19079202),(false,19074116,4558114),(true,9668644,4475042),(true,10751044,5509699),(true,13997124,8525382),(true,15080548,19046535),(true,14983332,19013801)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good6 : group6.all shape = true := by decide +kernel
def group7 : List F := [(true,19445830,1383634),(true,18327844,19141770),(true,19245284,19010827),(true,18230532,19042572),(true,19312932,19141773),(false,19074126,15116898),(true,16198692,8982703),(false,19375328,17831150),(false,19375329,18915534),(false,19375332,4564078)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good7 : group7.all shape = true := by decide +kernel
def group8 : List F := [(true,19445824,13646962),(false,19375344,2605454),(true,18254884,19140785),(false,19444033,18915537),(false,19444036,4304177),(false,19444046,15125841),(true,19445840,12101138),(false,19444048,2634225),(false,20224161,19142693),(false,20224164,3452037)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good8 : group8.all shape = true := by decide +kernel
def group9 : List F := [(true,19371110,1382643),(false,20224174,20395333),(true,10751059,15092803),(true,12915763,13061189),(true,13997139,15092806),(true,15080563,15075943),(true,16163059,20394056),(true,14983347,14758505),(true,18327859,13219914),(true,19245299,20330571)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good9 : group9.all shape = true := by decide +kernel
def group10 : List F := [(true,19312947,20394061),(false,20424960,5260527),(false,20424961,18913551),(false,20424964,3515535),(true,19371104,14123123),(false,20424974,20392367),(true,16198707,20394063),(false,20224176,16255365),(false,20487264,5807107),(false,20487265,18913539)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good10 : group10.all shape = true := by decide +kernel
def group11 : List F := [(false,20487278,20363587),(true,18254899,13061201),(false,20487280,16265283),(true,19371120,12068403),(true,19371108,19141779),(false,20526432,5800178),(false,20526436,3286386),(true,19445843,20330578),(false,20526446,20395346),(false,20526448,15806994)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem good11 : group11.all shape = true := by decide +kernel
def frames : List F := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11
theorem checked : ∀ f ∈ frames, shape f = true := by
  apply List.all_eq_true.mp
  simp [frames,List.all_append,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11]
end PEqualNP.Outside.L_meta_9838.ThetaFrames
