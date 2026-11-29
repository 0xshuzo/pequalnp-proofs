import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9341.OvalCoupling
open Finset
abbrev V := Fin 21
abbrev Oval := Fin 168
def rowMask : Array Nat := #[1369,2738,4157,5476,8314,9507,10952,12359,16628,19014,20681,21904,24718,31233,33256,33969,36355,38028,41362,43808,49436,50245,53537,62466,66512,67209,67938,72710,76056,76865,82724,87616,98872,100490,102917,107074,124932,133024,133195,134418,135876,139907,141361,145420,147981,152112,153730,164625,165448,175232,196905,197744,200980,205834,214148,229569,249864,262315,264729,266048,266390,268836,270545,271752,279814,282722,286757,290840,295235,295962,304224,307460,329250,330896,336641,350464,362529,393810,395488,401960,411668,428296,459138,499728,524630,525327,529458,532096,532780,536849,537672,541090,543504,550017,559628,561283,565444,573514,581680,590470,591924,595977,608448,614920,658500,661792,673282,700928,706561,725058,729093,787620,790976,803081,803920,819221,823336,856592,918276,999456,1049260,1050654,1053329,1054755,1058916,1064192,1065560,1066753,1073698,1075344,1082180,1087008,1100034,1115173,1118529,1119256,1122566,1130888,1147028,1163360,1179733,1180940,1183848,1191954,1196193,1216896,1229840,1311239,1317000,1323584,1329217,1346564,1401856,1413122,1450116,1458186,1575240,1575953,1581952,1606162,1607840,1638442,1646672,1704195,1713184,1836552,1900673,1998912]
def colMask : Array Nat := #[872450,1744900,385088,1392649,770176,608268,688147,115736,1540352,1216536,360978,1376294,231472,32862,983553,860420,536604,335921,721956,655437,462944,332056,328268,65724,1967106,796690,1720840,1073208,671842,540954,1443912,1310874,925888,664112,271448,656536,131448,1837061,578064,1593380,1344529,560148,573764,49265,301136,1343684,1081908,791620,790673,524597,805440,1851776,1328224,542896,1313072,788240,262896,633344,569410,1576971,1156128,1089609,623874,591907,1120296,1147528,100680,98530,595464,602272,590217,66665,1583240,1581346,527434,1049194,533320,1610880,1606401,559297,1085792,528993,1576480,525792,1266688,96272,1138820,1056791,215105,83014,82067,1247748,1183814,67862,143441,75284,197905,201360,197060,1190928,1204544,25170,1180434,133330,1069329,1065541,1054868,1237,4948,1066640,19792,1124609,1115651,72258,1118594,79168,74433,1057986,1055809,1051584,436225,192544,304134,57868,180489,16431,430210,268302,166028,164134,398345,270477,135724,289032,280074,286882,150568,395810,402720,394120,316672,284705,311937,50340,297732,263717,266660,48136,41507,33931,37642,12585,2474,9896,36129,39584,152067,28934,134151,144516,140037,158336,148866,24068,18821,14467,12034,6017]
def matrix : Array Nat := #[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def row (o : Oval) (i : V) : Nat := if (rowMask[o.val]?.getD 0).testBit i.val then 1 else 0
def col (o : Oval) (j : V) : Nat := if (colMask[o.val]?.getD 0).testBit j.val then 1 else 0
def incid (i j : V) : Bool := (matrix[i.val]?.getD 0).testBit j.val
def line (j : V) (f : V → Nat) := ∑ i : V, if incid i j then f i else 0
def point (i : V) (f : V → Nat) := ∑ j : V, if incid i j then f j else 0
set_option maxHeartbeats 0 in
theorem perOval : ∀ (o : Oval) (i : V),
    line i (row o) + 2 * col o i = 2 ∧ point i (col o) + 2 * row o i = 2 := by decide +kernel
set_option maxHeartbeats 0 in
theorem masses : ∀ o : Oval, (∑ i : V, row o i) = 6 ∧ (∑ i : V, col o i) = 6 := by decide +kernel

theorem adjoint (u v : V → Nat) :
    (∑ i : V, u i * point i v) = ∑ j : V, v j * line j u := by
  unfold point line
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : incid i j <;> simp [h, Nat.mul_comm]

theorem equalOverlap (p q : Oval) :
    (∑ i : V, row p i * row q i) = ∑ j : V, col p j * col q j := by
  have a := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
    (fun i _ => congrArg (fun x => row p i * x) (perOval q i).2)
  have b := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
    (fun j _ => congrArg (fun x => col q j * x) (perOval p j).1)
  change (∑ i : V, row p i * (point i (col q) + 2 * row q i)) =
    ∑ i : V, row p i * 2 at a
  change (∑ j : V, col q j * (line j (row p) + 2 * col p j)) =
    ∑ j : V, col q j * 2 at b
  have term (x y : Nat) : x * (2 * y) = (x*y)*2 := by ring
  have swap (x y : Nat) : x * (2 * y) = (y*x)*2 := by ring
  simp only [Nat.mul_add, Finset.sum_add_distrib, term, ← Finset.sum_mul] at a
  simp only [Nat.mul_add, Finset.sum_add_distrib, swap, ← Finset.sum_mul] at b
  rw [adjoint, (masses p).1] at a
  rw [(masses q).2] at b
  omega

def rowsAt (S : Finset Oval) (i : V) := ∑ o ∈ S, row o i
def colsAt (S : Finset Oval) (i : V) := ∑ o ∈ S, col o i

theorem probe (S : Finset Oval) (p : Oval) :
    (∑ i : V, row p i * rowsAt S i) = ∑ j : V, col p j * colsAt S j := by
  unfold rowsAt colsAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S)]
  exact Finset.sum_congr rfl fun o _ => equalOverlap p o
end PEqualNP.Outside.L_meta_9341.OvalCoupling
