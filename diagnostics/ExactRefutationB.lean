import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_25905_aux
abbrev R := Fin 60
abbrev J := Fin 3
abbrev P := R × J
abbrev V := Fin 45
abbrev K := Fin 10
abbrev Q := Fin 1024
abbrev Chart := Nat × Nat × Nat
def mix (a : J → Bool) : Prop := ∃ i j, a i ≠ a j
def raw : List (List Nat) := [[0,2,4],[7,9,11],[0,10,13],[10,15,16],[9,19,20],[22,24,27],[29,31,10],[9,6,18],[13,2,32],[35,23,36],[0,39,20],[3,40,12],[42,44,46],[18,23,48],[49,51,52],[54,57,33],[43,59,14],[61,22,31],[62,23,24],[64,40,30],[15,17,36],[13,15,67],[68,70,2],[36,49,67],[49,73,4],[45,61,41],[74,64,19],[19,53,2],[51,27,36],[75,55,23],[77,29,15],[7,23,79],[69,37,81],[11,34,31],[60,14,20],[26,29,30],[11,35,82],[5,81,71],[37,7,67],[33,26,84],[4,21,19],[87,5,21],[70,31,15],[20,76,51],[5,34,54],[23,29,27],[85,81,55],[15,35,47],[39,63,89],[88,80,63],[57,41,15],[27,57,79],[63,8,43],[72,1,82],[44,66,54],[33,87,15],[54,63,80],[42,19,85],[26,53,45],[59,60,75]]
def literal (p : P) : Nat := (raw.getD p.1.val []).getD p.2.val 0
def vOf (p : P) : V := ⟨literal p / 2 % 45,Nat.mod_lt _ (by decide)⟩
def sgn (p : P) := literal p % 2 == 1
def slots : Array Nat := #[0,0,0,0,0,0,1,1,0,2,0,0,1,0,0,0,0,0,0,0,3,2,1,1,1,1,0,0,1,0,2,0,1,2,0,2,0,0,0,2,2,0,1,0,0,0,0,1,1,0,1,0,3,1,0,4,1,0,1,2,2,1,1,3,3,0,0,0,3,2,2,1,3,0,1,1,1,2,0,1,3,4,1,4,1,1,3,1,1,5,0,1,4,2,6,0,1,4,0,4,1,3,2,5,2,2,2,4,5,2,0,2,1,1,5,3,2,2,3,0,3,3,5,0,4,4,2,5,6,5,1,2,5,3,2,7,3,4,1,2,3,7,4,1,1,1,0,1,3,2,1,3,8,5,2,1,3,3,2,1,3,1,2,3,4,3,1,9,5,4,4,3,6,2,6,2,3,1,3,2]
def key (p : P) : K := ⟨slots[3*p.1.val+p.2.val]?.getD 0 % 10,Nat.mod_lt _ (by decide)⟩
def os : Array (Array Nat) := #[#[0,6,30,160],#[1,25,33,68,83],#[2,74,111,120,124,132],#[3,22,93,115],#[4,12,21,157],#[5,7,9,20,99,108],#[8,24,35,63],#[10,50,60,64,92,103,128,141,152,167],#[11,61],#[13,23,39,80,81,122,172],#[14,32,104,121,125,129],#[15,28,40,52,55,89,94,135],#[16,56],#[17,85,105,118,137,153,174],#[18,91,106,136],#[19,53,59,101,107,127],#[26,47,117,165],#[27,100,109,133,142],#[29,62,69,86,97,114],#[31,144],#[34,58,77,151],#[36,48,158,171],#[37,75,162,176],#[38,143],#[41,42,70,72],#[43,84,131],#[44,82,175],#[45,88,134,140,164,168],#[46,150,154],#[49,177],#[51,76,102,178],#[54,145,149,156,169],#[57,79],#[65,71,116,163],#[66,96],#[67,113,126],#[73,159],#[78,87,179],#[90,130],#[95,155],#[98,112,139,148,170],#[110,161],#[119,138,173],#[123,166],#[146,147]]
def atSlot (v : V) (k : K) : P :=
  let z := (os[v.val]?.getD #[])[k.val]?.getD 0
  (⟨z/3%60,Nat.mod_lt _ (by decide)⟩,⟨z%3,Nat.mod_lt _ (by decide)⟩)
def deg (v : V) := (os[v.val]?.getD #[]).size
def am : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def anchorBit (v : V) (k : K) := (am[v.val]?.getD 0).testBit k.val
def anchors : List P := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(3,1),(3,2),(4,1),(4,2),(5,0),(5,1),(5,2),(6,0),(6,1),(8,2),(9,0),(9,2),(10,1),(11,1),(12,0),(12,1),(12,2),(13,2),(14,1),(14,2),(15,0),(15,1),(16,1),(17,0),(18,0),(19,0),(21,2),(22,0),(22,1),(24,1),(26,0),(30,0),(31,2),(32,2),(36,2),(39,2),(41,0),(48,2)]
def tables : Array (List Chart) := #[[(2,1,1451424034654),(4,2,12824780665506),(8,2,7395942069924)],[(4,1,22630412940637),(8,1,1451695619421),(2,8,28645242466537),(16,6,17901415640852)],[(2,9,27857149495643),(8,4,4030948363954),(4,8,31153423724873),(8,32,6561681968913),(16,8,24361145200874),(6,1,22630412940635),(8,2,7327256069794),(32,8,28622690119914)],[(2,1,7318715495670),(4,2,12538901721699),(8,2,640628127462)],[(2,1,6769362334958),(4,2,27865656593161),(8,2,24507069205222)],[(8,1,6768994284956),(2,8,10179060181450),(32,9,29987453274203),(16,32,1864057649046),(4,17,22048640437916)],[(2,1,6539129622294),(4,1,10179060181386),(8,4,22630412940573)],[(8,4,22630412940573),(32,8,17296108737123),(2,32,22385271475988),(72,1,26789736886281),(512,64,2141083045654),(4,8,30631476496995),(12,321,22353681026076),(16,36,1193959570781),(288,512,33792809226345),(256,24,13088389100131),(64,516,31187783463241),(136,65,22357894860316),(8,224,22355296881948),(512,292,2027133865749),(128,516,15075343168793)],[(2,1,13135731650659)],[(4,1,27865621989657),(2,4,7318715495670),(8,2,10408597926153),(16,2,17282956447979),(32,14,24224374190318),(64,6,12816274321643)],[(8,1,24361547854062),(2,8,12824780665506),(16,1,24361145200874),(32,8,33715534611106),(4,33,10952180773129)],[(4,1,7327335765670),(16,4,27857036325209),(32,4,10271158972681),(128,5,14802346316041),(2,128,26429035409642),(8,35,34082052624997),(64,128,12538901721699)],[(2,1,7327335763622)],[(2,4,24230484217590),(8,2,1468871019869),(4,9,15077496866073),(4,64,10953787199753),(32,4,22095714553244),(64,16,24230584897270),(16,10,15351934357769),(24,1,27857036312921)],[(2,8,1193959570781),(8,4,15351833694473),(4,8,19832538377974),(8,2,33990412501666),(10,1,33732948563225)],[(8,1,17205647078681),(16,3,15351833710857),(2,16,1136679202202),(4,18,10404302958857),(18,32,3996588592822),(32,18,31187783463241),(18,4,24780069097206),(52,1,15094944122137)],[(8,1,6539129556758),(2,9,10174502021514),(4,9,33715501068962)],[(2,4,22808561305268),(8,3,6561681968917),(4,9,33320314440025),(12,1,8756410289941),(16,2,15075343168793)],[(16,1,26427961405674),(8,16,1468875226461),(2,8,22048640438172),(4,19,13084174872675),(32,5,640628127462)],[(2,1,12824780141218)],[(2,4,10404302958857),(6,1,22214068499805),(4,2,24780068081398),(8,5,13088389165665)],[(4,1,15075349460249),(2,4,13101836962466),(8,2,22368097767188)],[(8,1,15075347363097),(2,8,24230580702966),(4,10,34535154026843)],[(2,1,15075343168793)],[(4,1,24984905282533),(8,1,7327222593188),(2,12,10953854300425)],[(2,1,24230484217590),(4,2,1468837477725)],[(4,1,10953787191561),(2,5,17282956447979)],[(16,1,10174367803786),(32,16,22108652867476),(2,48,10271158972681),(4,49,1864023701158),(8,21,29317454557858)],[(2,1,25009601631861),(4,2,22095714553244)],[(2,1,22081998255453)],[(4,2,10952180773129),(2,8,22080924513629),(8,2,13102373833378),(2,4,24231117573878),(6,1,34080978883173)],[(8,1,10677302883609),(2,9,12824780141218),(4,9,30416966185634),(16,1,10262703321417)],[(2,1,24775774162678)],[(2,1,12545369213666),(4,9,640628127462),(8,4,34535154026843),(12,2,13075584938083)],[(2,1,33715496600226)],[(2,4,31153423724873),(4,2,3996588625590),(6,1,33698316731042)],[(2,1,27788430018907)],[(2,1,10271158972681),(4,1,22081998255453)],[(2,1,33715534611106)],[(2,1,22095714553244)],[(8,1,369363860829),(4,8,29317454557858),(16,1,23048983383828),(2,28,31153423724873)],[(2,1,27788430018907)],[(2,1,29317454557858),(4,1,12816274321643)],[(2,1,2027133865749)],[(2,1,4767405903197)]]
def choices (v : V) := tables[v.val]?.getD []
def deletion : Array Nat := #[12553959148192,6632188671230,10179060181450,22048640437916,24507069205238,7327335767718,5196918814612,7318715495670,6539129622294,26427961667818,12824780665506,12553959148194,20109020531430,2920800057062,24230517788406,10174502021514,13101836962466,1102319463834,7327335763622,24780069129974,22048640438172,12553959148258,33732676469410,12545369213666,7327222593188,24230580702966,24775774162678,17901415640852,24230484217590,24913213116150,33990412518050,22645470367132,33715496600226,1864057649046,24232191315702,19832538377974,1864120563366,4030948363958,640628127462,33715501068962,24361547854062,24361145200874,3996588625590,33715534611106,28622690119914,19832538394358,29317454557858,20109028920038,12824780141218,30416966185634,22095982923166,22095714553244,24507069205222,7395942069924,649218061988,33157238223082,24921668767414,22368097767188,24230584897270,13102373833378]
def delAtom (d : R) (v : V) := (deletion[d.val]?.getD 0).testBit v.val
def hit (q : Q) (k : K) := q.val.testBit k.val
def alive (v : V) (q : Q) := (List.finRange 10).any (fun j => decide (j.val < deg v) && hit q j)
def anchored (v : V) (q : Q) := (List.finRange 10).any (fun j => anchorBit v j && hit q j)
def fits (a : Chart) (q : Q) :=
  (q.val &&& a.1 == a.1) && (q.val &&& a.2.1 == 0)
def atom (v : V) (q : Q) (a : Chart) (p : P) :=
  if vOf p = v then hit q (key p) else a.2.2.testBit (vOf p).val
def permits (v : V) (a : Chart) (p : P) (mono : Bool) :=
  let wanted := mono != sgn p
  if vOf p = v then
    if wanted then !(a.2.1.testBit (key p).val) else !(a.1.testBit (key p).val)
  else a.2.2.testBit (vOf p).val == wanted
def bans (v : V) (a : Chart) (r : R) (m : Bool) :=
  !(permits v a (r,0) m && permits v a (r,1) m && permits v a (r,2) m)
def dataOK (v : V) : Bool :=
  (List.finRange 1024).all (fun q => !(alive v q) || anchored v q || (choices v).any (fun a => fits a q)) &&
  (choices v).all (fun a => (List.finRange 60).all (fun r => bans v a r false && bans v a r true))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data0 : dataOK 0 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data1 : dataOK 1 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data2 : dataOK 2 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data3 : dataOK 3 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data4 : dataOK 4 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data5 : dataOK 5 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data6 : dataOK 6 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data7 : dataOK 7 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data8 : dataOK 8 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data9 : dataOK 9 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data10 : dataOK 10 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data11 : dataOK 11 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data12 : dataOK 12 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data13 : dataOK 13 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data14 : dataOK 14 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data15 : dataOK 15 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data16 : dataOK 16 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data17 : dataOK 17 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data18 : dataOK 18 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data19 : dataOK 19 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data20 : dataOK 20 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data21 : dataOK 21 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data22 : dataOK 22 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data23 : dataOK 23 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data24 : dataOK 24 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data25 : dataOK 25 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data26 : dataOK 26 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data27 : dataOK 27 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data28 : dataOK 28 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data29 : dataOK 29 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data30 : dataOK 30 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data31 : dataOK 31 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data32 : dataOK 32 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data33 : dataOK 33 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data34 : dataOK 34 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data35 : dataOK 35 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data36 : dataOK 36 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data37 : dataOK 37 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data38 : dataOK 38 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data39 : dataOK 39 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data40 : dataOK 40 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data41 : dataOK 41 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data42 : dataOK 42 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data43 : dataOK 43 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem data44 : dataOK 44 = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem dataAll (v : V) : dataOK v = true := by
  fin_cases v
  · exact data0
  · exact data1
  · exact data2
  · exact data3
  · exact data4
  · exact data5
  · exact data6
  · exact data7
  · exact data8
  · exact data9
  · exact data10
  · exact data11
  · exact data12
  · exact data13
  · exact data14
  · exact data15
  · exact data16
  · exact data17
  · exact data18
  · exact data19
  · exact data20
  · exact data21
  · exact data22
  · exact data23
  · exact data24
  · exact data25
  · exact data26
  · exact data27
  · exact data28
  · exact data29
  · exact data30
  · exact data31
  · exact data32
  · exact data33
  · exact data34
  · exact data35
  · exact data36
  · exact data37
  · exact data38
  · exact data39
  · exact data40
  · exact data41
  · exact data42
  · exact data43
  · exact data44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem keyOK : ∀ p : P, atSlot (vOf p) (key p) = p ∧ (key p).val < deg (vOf p) ∧ (vOf p).val = literal p / 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem anchOK : ∀ v : V, ∀ k : K, anchorBit v k = true → atSlot v k ∈ anchors := by decide
theorem anchLen : anchors.length = 45 := by decide
def delGood (d r : R) : Bool :=
  let f := fun j : J => delAtom d (vOf (r,j)) != sgn (r,j)
  (f 0 != f 1) || (f 0 != f 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem delOk : ∀ d r : R, d ≠ r → delGood d r = true := by decide
theorem checkedNe : ∀ a b : Bool, (a != b) = true → a ≠ b := by decide
theorem delMix (d r : R) (hne : d ≠ r) : mix (fun j : J => delAtom d (vOf (r,j)) != sgn (r,j)) := by
  rcases Bool.or_eq_true_iff.mp (delOk d r hne) with h|h
  · exact ⟨0,1,checkedNe _ _ h⟩
  · exact ⟨0,2,checkedNe _ _ h⟩

theorem finmem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by simp
def enc (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Q := ⟨(1*b0.toNat+2*b1.toNat+4*b2.toNat+8*b3.toNat+16*b4.toNat+32*b5.toNat+64*b6.toNat+128*b7.toNat+256*b8.toNat+512*b9.toNat)%1024,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem encOk : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) (k : K), hit (enc b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) k = (![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] : K → Bool) k := by decide
theorem coding (f : K → Bool) : ∃ q : Q, ∀ k, hit q k = f k := by
  have eq : (![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9] : K → Bool) = f := by
    funext k; fin_cases k <;> rfl
  exact ⟨_,fun k => (encOk (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) k).trans (congrFun eq k)⟩
theorem unflip : ∀ x s : Bool, ((x != s) != s) = x := by decide

theorem goodBit : ∀ t on off : Bool, (t && on) = on → (t && off) = false →
    (if t then !off else !on) = true := by decide

theorem permits_self (v : V) (q : Q) (a : Chart) (p : P) (hf : fits a q = true) :
    permits v a p (atom v q a p != sgn p) = true := by
  have both := Bool.and_eq_true_iff.mp hf
  have hon : q.val &&& a.1 = a.1 := by simpa using both.1
  have hoff : q.val &&& a.2.1 = 0 := by simpa using both.2
  have left := congrArg (fun n : Nat => n.testBit (key p).val) hon
  have right := congrArg (fun n : Nat => n.testBit (key p).val) hoff
  simp only [Nat.testBit_and] at left right
  unfold permits
  rw [unflip]
  by_cases h : vOf p = v
  · simp only [if_pos h, atom]
    apply goodBit
    · exact left
    · exact right.trans (by simp)
  · simp [atom,h]

theorem certified (v : V) (q : Q) (hl : alive v q = true) (hn : anchored v q = false) :
    ∃ a : Chart, ∀ r : R, mix (fun j => atom v q a (r,j) != sgn (r,j)) := by
  obtain ⟨cover,shape⟩ := Bool.and_eq_true_iff.mp (dataAll v)
  have cc := List.all_eq_true.mp cover q (finmem q)
  simp only [hl,hn,Bool.not_true,Bool.false_or] at cc
  obtain ⟨a,ha,hf⟩ := List.any_eq_true.mp cc
  refine ⟨a,?_⟩
  intro r
  let g := fun j : J => atom v q a (r,j) != sgn (r,j)
  change mix g
  by_contra hm
  have same (j : J) : g j = g 0 := by
    by_contra ne
    exact hm ⟨j,0,ne⟩
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp shape a ha) r (finmem r))
  have ban : bans v a r (g 0) = true := by
    cases g 0
    · exact hh.1
    · exact hh.2
  have yes (j : J) : permits v a (r,j) (g 0) = true := by
    rw [← same j]
    exact permits_self v q a (r,j) hf
  simpa [bans,yes] using ban

structure Project (n : Nat) where
  dst : Fin n → R
  src : Fin n → J → Fin n
  tag : Fin n → V
  compatible : ∀ c j, tag (src c j) = vOf (dst c,j)
  used : ∀ x, ∃ c j, src c j = x
  bad : ∀ B : Fin n → Bool, ¬ ∀ c, mix (fun j => B (src c j) != sgn (dst c,j))

theorem dstSurj {n : Nat} (T : Project n) : Function.Surjective T.dst := by
  intro d
  by_contra miss
  apply T.bad (fun x => delAtom d (T.tag x))
  intro c
  have ne : d ≠ T.dst c := fun he => miss ⟨c,he.symm⟩
  simpa only [T.compatible] using delMix d (T.dst c) ne
theorem marked {n : Nat} (T : Project n) (rep : R → Fin n) (hr : ∀ d, T.dst (rep d) = d)
    (x : Fin n) :
    (∃ p ∈ anchors, T.src (rep p.1) p.2 = x) ∨
    ∃ c : Fin n, c ≠ rep (T.dst c) ∧ ∃ j, T.src c j = x ∨ T.src (rep (T.dst c)) j = x := by
  classical
  by_contra missing
  have notA (p : P) (hp : p ∈ anchors) : T.src (rep p.1) p.2 ≠ x :=
    fun he => missing (Or.inl ⟨p,hp,he⟩)
  let rp := fun p : P => T.src (rep p.1) p.2
  let v := T.tag x
  have tagRep (p : P) : T.tag (rp p) = vOf p := by
    rcases p with ⟨r,j⟩
    change T.tag (T.src (rep r) j) = vOf (r,j)
    rw [T.compatible,hr]
  have sync (c : Fin n) (j : J) : T.src c j = x ↔ rp (T.dst c,j) = x := by
    by_cases h : c = rep (T.dst c)
    · change T.src c j = x ↔ T.src (rep (T.dst c)) j = x
      exact iff_of_eq (congrArg (fun z => T.src z j = x) h)
    · exact iff_of_false (fun he => missing (Or.inr ⟨c,h,j,Or.inl he⟩))
                         (fun he => missing (Or.inr ⟨c,h,j,Or.inr he⟩))
  obtain ⟨q,hq⟩ := coding (fun k => decide (rp (atSlot v k) = x))
  have consistent (p : P) (hp : vOf p = v) : hit q (key p) = decide (rp p = x) := by
    rw [hq,← hp,(keyOK p).1]
  have live : alive v q = true := by
    obtain ⟨c,j,eq⟩ := T.used x
    let p : P := (T.dst c,j)
    have he : rp p = x := (sync c j).mp eq
    have hv : vOf p = v := (tagRep p).symm.trans (congrArg T.tag he)
    apply List.any_eq_true.mpr
    refine ⟨key p,finmem _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact decide_eq_true (hv ▸ (keyOK p).2.1)
    · simp [consistent p hv,he]
  have cold : anchored v q = false := by
    cases h : anchored v q
    · rfl
    · exfalso
      obtain ⟨k,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
      exact notA _ (anchOK v k ha) (of_decide_eq_true ((hq k).symm.trans hb))
  obtain ⟨a,good⟩ := certified v q live cold
  let B := fun w : Fin n => if T.tag w = v then decide (w = x) else a.2.2.testBit (T.tag w).val
  have value (c : Fin n) (j : J) : B (T.src c j) = atom v q a (T.dst c,j) := by
    dsimp only [B,atom]
    rw [T.compatible]
    by_cases h : vOf (T.dst c,j) = v
    · simp only [if_pos h,consistent _ h]
      simp only [sync c j]
    · simp [h]
  apply T.bad B
  intro c
  simpa only [value] using good (T.dst c)

set_option maxHeartbeats 3000000 in
theorem countGeneric {n : Nat} {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (dc : Fintype.card D = 60) (hc3 : Fintype.card H = 3)
    (anchors : List (D × H)) (anchLen : anchors.length = 45)
    (dst : Fin n → D) (src : Fin n → H → Fin n) (rep : D → Fin n)
    (hr : ∀ d, dst (rep d) = d) (hn : n ≤ 60)
    (covering : ∀ x : Fin n, (∃ p ∈ anchors, src (rep p.1) p.2 = x) ∨
      ∃ c : Fin n, c ≠ rep (dst c) ∧ ∃ j, src c j = x ∨ src (rep (dst c)) j = x) : False := by
  classical
  have hinj : Function.Injective rep := (show Function.LeftInverse dst rep from hr).injective
  let prim := (Finset.univ : Finset D).image rep
  let extra := (Finset.univ : Finset (Fin n)) \ prim
  let sides := extra ×ˢ (Finset.univ : Finset H)
  let A := anchors.toFinset.image (fun p => src (rep p.1) p.2)
  let B := sides.image (fun z => src z.1 z.2)
  let C := sides.image (fun z => src (rep (dst z.1)) z.2)
  have pc : prim.card = 60 := by simp only [prim,Finset.card_image_of_injective _ hinj,Finset.card_univ,dc]
  have hn0 : 60 ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ prim)
    simpa only [pc,Finset.card_univ,Fintype.card_fin] using h
  have ec : extra.card = n - 60 := by
    simp [extra,Finset.card_sdiff_of_subset (Finset.subset_univ prim),pc]
  have sc : sides.card = (n - 60) * 3 := by simp only [sides,Finset.card_product,Finset.card_univ,ec,hc3]
  have ac : A.card ≤ 45 := calc
    _ ≤ anchors.toFinset.card := Finset.card_image_le
    _ ≤ anchors.length := List.toFinset_card_le _
    _ = _ := anchLen
  have bc : B.card ≤ sides.card := Finset.card_image_le
  have cc : C.card ≤ sides.card := Finset.card_image_le
  have cover : (Finset.univ : Finset (Fin n)) ⊆ A ∪ B ∪ C := by
    intro x _
    rcases covering x with ⟨p,hp,e⟩|⟨c,hc,j,hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,e⟩))
    · have he : c ∈ extra := by
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro hm
        obtain ⟨d,_,hd⟩ := Finset.mem_image.mp hm
        subst c
        exact hc (by rw [hr])
      have hz : (c,j) ∈ sides := Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩
      rcases hj with e|e
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,j),hz,e⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c,j),hz,e⟩)
  have low := Finset.card_le_card cover
  rw [Finset.card_univ,Fintype.card_fin] at low
  have hi := Finset.card_union_le (A ∪ B) C
  have hi' := Finset.card_union_le A B
  omega
theorem impossible {n : Nat} (hn : n ≤ 60) (T : Project n) : False := by
  classical
  choose rep hr using dstSurj T
  exact countGeneric (D := R) (H := J) (by decide) (by decide) anchors anchLen T.dst T.src rep hr hn (marked T rep hr)
def naeL (F : List (List Nat)) (A : Nat → Bool) (c : Nat) : Prop :=
  ∃ p : Nat, p < (F.getD c []).length ∧ ∃ q : Nat, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
def bad (F : List (List Nat)) := ¬ ∃ A : Nat → Bool, ∀ c : Nat, c < F.length → naeL F A c
def img (f : Nat → Nat) (l : Nat) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def onto (Cp F : List (List Nat)) (f : Nat → Nat) :=
  ∀ c : Nat, c < Cp.length → ∃ d : Nat, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
def sq (F : List (List Nat)) :=
  (∀ c : Nat, c < F.length → ∀ p : Nat, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : Nat, v < F.length → ∃ c : Nat, c < F.length ∧ ∃ p : Nat, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

theorem getMap {α β : Type} (l : List α) (g : α → β) (i : Nat) (d : α) (b : β) (h : i < l.length) :
    (l.map g).getD i b = g (l.getD i d) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (by simpa using h)

theorem signNorm (x : Bool) (f : Nat → Nat) (l : Nat) :
    ((x != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) = (x != (img f l % 2 == 1)) := by
  have k : f (l/2) % 2 = 0 ∨ f (l/2) % 2 = 1 := by omega
  have s : l % 2 = 0 ∨ l % 2 = 1 := by omega
  have eq : img f l % 2 = (f (l/2) % 2 + l % 2) % 2 := by unfold img; omega
  rw [eq]
  rcases k with k|k <;> rcases s with s|s <;> cases x <;> simp [k,s]

set_option maxRecDepth 10000 in
theorem tripleLen : ∀ d : R, (raw.getD d.val []).length = 3 := by decide

theorem physical (cp : List (List Nat)) (f : Nat → Nat) (hsq : sq cp) (hbad : bad cp)
    (ho : onto cp raw f) : Nonempty (Project cp.length) := by
  classical
  have hd (c : Fin cp.length) : ∃ d : R, (cp.getD c.val []).map (img f) = raw.getD d.val [] := by
    obtain ⟨r,hr,he⟩ := ho c.val c.isLt
    exact ⟨⟨r,hr⟩,he⟩
  choose dst hdst using hd
  have len (c : Fin cp.length) : (cp.getD c.val []).length = 3 := by
    have h := congrArg List.length (hdst c)
    simpa only [List.length_map,tripleLen] using h
  have inrow (c : Fin cp.length) (j : J) : j.val < (cp.getD c.val []).length := by
    rw [len]
    exact j.isLt
  let lit := fun (c : Fin cp.length) (j : J) => (cp.getD c.val []).getD j.val 0
  have small (c : Fin cp.length) (j : J) : lit c j / 2 < cp.length := hsq.1 _ c.isLt _ (inrow c j)
  let src := fun c j => (⟨lit c j / 2,small c j⟩ : Fin cp.length)
  let tag := fun w : Fin cp.length => (⟨f w.val / 2 % 45,Nat.mod_lt _ (by decide)⟩ : V)
  have mapped (c : Fin cp.length) (j : J) : img f (lit c j) = literal (dst c,j) := by
    have hh := congrArg (fun l : List Nat => l.getD j.val 0) (hdst c)
    change ((cp.getD c.val []).map (img f)).getD j.val 0 = _ at hh
    exact (getMap (cp.getD c.val []) (img f) j.val 0 0 (inrow c j)).symm.trans hh
  refine ⟨⟨dst,src,tag,?_,?_,?_⟩⟩
  · intro c j
    apply Fin.ext
    change (f (lit c j / 2) / 2) % 45 = (literal (dst c,j) / 2) % 45
    rw [← mapped]
    unfold img
    omega
  · intro w
    obtain ⟨c,hc,p,hp,he⟩ := hsq.2 w.val w.isLt
    let i : Fin cp.length := ⟨c,hc⟩
    have hpi : p < 3 := hp.trans_le (len i).le
    exact ⟨i,⟨p,hpi⟩,Fin.ext he⟩
  · intro B h
    apply hbad
    let A := fun w : Nat => if hw : w < cp.length then B ⟨w,hw⟩ != (f w % 2 == 1) else false
    refine ⟨A,?_⟩
    have eq (c : Fin cp.length) (j : J) :
        (A (lit c j / 2) != (lit c j % 2 == 1)) = (B (src c j) != sgn (dst c,j)) := by
      dsimp only [A]
      rw [dif_pos (small c j)]
      change ((B (src c j) != (f (lit c j / 2) % 2 == 1)) != (lit c j % 2 == 1)) = _
      rw [signNorm,mapped]
      rfl
    intro i hi
    let c : Fin cp.length := ⟨i,hi⟩
    obtain ⟨a,b,ne⟩ := h c
    refine ⟨a.val,inrow c a,b.val,inrow c b,?_⟩
    change (A (lit c a / 2) != (lit c a % 2 == 1)) ≠ (A (lit c b / 2) != (lit c b % 2 == 1))
    simpa only [eq] using ne

end PEqualNP.Outside.L_lib_25905_aux

theorem PEqualNP.Outside.L_lib_25905 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 60) := by
  intro he
  obtain ⟨cp,f,hf,hn⟩ := he PEqualNP.Outside.L_lib_25905_aux.raw rfl
  obtain ⟨T⟩ := PEqualNP.Outside.L_lib_25905_aux.physical cp f hf.1 hf.2.1 hf.2.2.2
  exact PEqualNP.Outside.L_lib_25905_aux.impossible hn T
