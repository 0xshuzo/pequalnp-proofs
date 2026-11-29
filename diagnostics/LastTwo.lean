import PEqualNP.Defs
namespace Plane9341.Nine
open Finset
abbrev O := Fin 168
abbrev A := Fin 40
abbrev V := Fin 8
def dualPrice (w : A → ℤ) (v : V → ℤ) (h : A → O → ℤ) (g : V → O → ℤ) (o : O) :=
    (∑ i, w i * h i o) + ∑ j, v j * g j o

theorem impossible (S : Finset O) (sz : S.card = 9)
    (w : A → ℤ) (v : V → ℤ) (d : V → ℤ) (h : A → O → ℤ) (g : V → O → ℤ)
    (pos : ∀ i, 0 ≤ w i) (hit : ∀ i, 1 ≤ ∑ o ∈ S, h i o)
    (deg : ∀ j, ∑ o ∈ S, g j o = d j) (cap : ℤ)
    (limit : ∀ o, dualPrice w v h g o ≤ cap)
    (strict : 9*cap < (∑ i, w i) + ∑ j, v j*d j) : False := by
  have lo : (∑ i, w i) ≤ ∑ i, w i * (∑ o ∈ S, h i o) := by
    apply Finset.sum_le_sum
    intro i _
    simpa using mul_le_mul_of_nonneg_left (hit i) (pos i)
  have hi := Finset.sum_le_sum (s := S) fun o _ => limit o
  simp only [dualPrice, Finset.sum_add_distrib] at hi
  have a : (∑ i, w i * (∑ o ∈ S, h i o)) = ∑ o ∈ S, ∑ i, w i * h i o := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have b : (∑ j, v j * d j) = ∑ o ∈ S, ∑ j, v j * g j o := by
    simp_rw [← deg, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [a] at lo
  rw [b] at strict
  simp [sz] at hi
  linarith

def rows : Array Nat := #[1369,2738,4157,5476,8314,9507,10952,12359,16628,19014,20681,21904,24718,31233,33256,33969,36355,38028,41362,43808,49436,50245,53537,62466,66512,67209,67938,72710,76056,76865,82724,87616,98872,100490,102917,107074,124932,133024,133195,134418,135876,139907,141361,145420,147981,152112,153730,164625,165448,175232,196905,197744,200980,205834,214148,229569,249864,262315,264729,266048,266390,268836,270545,271752,279814,282722,286757,290840,295235,295962,304224,307460,329250,330896,336641,350464,362529,393810,395488,401960,411668,428296,459138,499728,524630,525327,529458,532096,532780,536849,537672,541090,543504,550017,559628,561283,565444,573514,581680,590470,591924,595977,608448,614920,658500,661792,673282,700928,706561,725058,729093,787620,790976,803081,803920,819221,823336,856592,918276,999456,1049260,1050654,1053329,1054755,1058916,1064192,1065560,1066753,1073698,1075344,1082180,1087008,1100034,1115173,1118529,1119256,1122566,1130888,1147028,1163360,1179733,1180940,1183848,1191954,1196193,1216896,1229840,1311239,1317000,1323584,1329217,1346564,1401856,1413122,1450116,1458186,1575240,1575953,1581952,1606162,1607840,1638442,1646672,1704195,1713184,1836552,1900673,1998912]
def cols : Array Nat := #[872450,1744900,385088,1392649,770176,608268,688147,115736,1540352,1216536,360978,1376294,231472,32862,983553,860420,536604,335921,721956,655437,462944,332056,328268,65724,1967106,796690,1720840,1073208,671842,540954,1443912,1310874,925888,664112,271448,656536,131448,1837061,578064,1593380,1344529,560148,573764,49265,301136,1343684,1081908,791620,790673,524597,805440,1851776,1328224,542896,1313072,788240,262896,633344,569410,1576971,1156128,1089609,623874,591907,1120296,1147528,100680,98530,595464,602272,590217,66665,1583240,1581346,527434,1049194,533320,1610880,1606401,559297,1085792,528993,1576480,525792,1266688,96272,1138820,1056791,215105,83014,82067,1247748,1183814,67862,143441,75284,197905,201360,197060,1190928,1204544,25170,1180434,133330,1069329,1065541,1054868,1237,4948,1066640,19792,1124609,1115651,72258,1118594,79168,74433,1057986,1055809,1051584,436225,192544,304134,57868,180489,16431,430210,268302,166028,164134,398345,270477,135724,289032,280074,286882,150568,395810,402720,394120,316672,284705,311937,50340,297732,263717,266660,48136,41507,33931,37642,12585,2474,9896,36129,39584,152067,28934,134151,144516,140037,158336,148866,24068,18821,14467,12034,6017]

def flag (o : O) (r c : Nat) : ℤ :=
  if (rows[o.val]?.getD 0).testBit r && (cols[o.val]?.getD 0).testBit c then 1 else 0
def touches (o : O) (i : Nat) : ℤ :=
  if (if i < 21 then (rows[o.val]?.getD 0).testBit i else (cols[o.val]?.getD 0).testBit (i-21)) then 1 else 0
namespace End0
def r : Array Nat := #[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,7,7,7,7,9,9,9,9,10,10,11,11,11,11,12,12,12,12,15,15,16,16,19,19]
def c : Array Nat := #[6,9,18,19,3,9,10,19,3,5,10,17,5,6,17,18,10,17,18,19,3,6,17,19,4,13,3,5,6,9,5,9,10,18,7,8,7,8,4,13]
def weight : Array Int := #[4,2,4,2,2,5,2,4,5,2,5,2,4,2,5,2,2,4,2,4,4,5,2,2,7,2,2,4,2,5,2,2,5,4,7,2,2,7,2,7]
def fiber : Array Nat := #[10,15,16,19,25,28,29,34]
def price : Array Int := #[3,-6,-6,3,-6,3,3,-6]
def required : Array Int := #[4,2,2,4,2,4,4,2]

def w (i : A) := weight[i.val]?.getD 0
def v (j : V) := price[j.val]?.getD 0
def d (j : V) := required[j.val]?.getD 0
def h (i : A) (o : O) := flag o (r[i.val]?.getD 0) (c[i.val]?.getD 0)
def g (j : V) (o : O) := touches o (fiber[j.val]?.getD 0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem priceCheck : ∀ o, dualPrice w v h g o ≤ 13 := by decide +kernel
theorem exclude (S : Finset O) (sz : S.card = 9)
    (hit : ∀ i, 1 ≤ ∑ o ∈ S, h i o) (deg : ∀ j, ∑ o ∈ S, g j o = d j) : False :=
  impossible S sz w v d h g (by decide +kernel) hit deg 13 priceCheck (by decide +kernel)
end End0
namespace End1
def r : Array Nat := #[0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,5,5,5,5,8,8,10,10,13,13,13,13,16,16,17,17,17,17,19,19,20,20,20,20]
def c : Array Nat := #[3,6,10,18,3,9,10,19,5,6,17,18,5,9,17,19,3,6,17,19,1,20,11,14,5,6,10,19,1,20,5,9,10,18,11,14,3,9,17,18]
def weight : Array Int := #[1,2,1,1,2,1,2,1,1,1,2,1,1,2,1,1,1,2,1,1,1,2,1,2,2,1,1,1,2,1,1,2,1,2,2,1,2,1,2,1]
def fiber : Array Nat := #[8,10,16,19,22,32,35,41]
def price : Array Int := #[-2,1,-2,1,1,-2,-2,1]
def required : Array Int := #[2,4,2,4,4,2,2,4]

def w (i : A) := weight[i.val]?.getD 0
def v (j : V) := price[j.val]?.getD 0
def d (j : V) := required[j.val]?.getD 0
def h (i : A) (o : O) := flag o (r[i.val]?.getD 0) (c[i.val]?.getD 0)
def g (j : V) (o : O) := touches o (fiber[j.val]?.getD 0)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem priceCheck : ∀ o, dualPrice w v h g o ≤ 6 := by decide +kernel
theorem exclude (S : Finset O) (sz : S.card = 9)
    (hit : ∀ i, 1 ≤ ∑ o ∈ S, h i o) (deg : ∀ j, ∑ o ∈ S, g j o = d j) : False :=
  impossible S sz w v d h g (by decide +kernel) hit deg 6 priceCheck (by decide +kernel)
end End1
end Plane9341.Nine
