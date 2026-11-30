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

theorem countAt (S : Finset Oval) (j : V) :
    line j (fun i => ∑ o ∈ S, row o i) + 2 * (∑ o ∈ S, col o j) = 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [line]
  | @insert o S ho ih =>
    simp only [Finset.sum_insert ho, Finset.card_insert_of_notMem ho]
    have apr : line j (fun i => row o i + ∑ t ∈ S, row t i)
        = line j (row o) + line j (fun i => ∑ t ∈ S, row t i) := by
      unfold line
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : incid i j <;> simp [h]
    rw [apr]
    have unit := (perOval o j).1
    omega

theorem pointAt (S : Finset Oval) (j : V) :
    point j (fun i => ∑ o ∈ S, col o i) + 2 * (∑ o ∈ S, row o j) = 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [point]
  | @insert o S ho ih =>
    simp only [Finset.sum_insert ho, Finset.card_insert_of_notMem ho]
    have apr : point j (fun i => col o i + ∑ t ∈ S, col t i)
        = point j (col o) + point j (fun i => ∑ t ∈ S, col t i) := by
      unfold point
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : incid j i <;> simp [h]
    rw [apr]
    have unit := (perOval o j).2
    omega

set_option maxHeartbeats 0 in
theorem mass : ∀ o : Oval, (∑ i : V, row o i) = 6 ∧ (∑ i : V, col o i) = 6 := by decide +kernel

def down (f : V → Nat) := fun i => f i - 3

theorem pointDown (f : V → Nat) (h : ∀ i, 3 ≤ f i) (i : V) :
    point i f = point i (down f) + 15 := by
  have allV : ∀ k : V, point k (fun _ => 3) = 15 := by decide +kernel
  rw [← allV i]
  unfold point
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases q : incid i j <;> simp [q, down, Nat.sub_add_cancel (h j)]

theorem centered (S : Finset Oval) (n : S.card = 13)
    (hr : ∀ i, 3 ≤ ∑ o ∈ S, row o i) (hc : ∀ i, 3 ≤ ∑ o ∈ S, col o i)
    (i : V) :
    point i (down fun j => ∑ o ∈ S, col o j) + 2 * ((∑ o ∈ S, row o i) - 3) = 5 ∧
    (∑ o ∈ S, row o i) ≤ 5 := by
  have e := pointAt S i
  rw [pointDown _ hc i, n] at e
  have hi := hr i
  omega

theorem total (S : Finset Oval) (n : S.card = 13) (hc : ∀ i, 3 ≤ ∑ o ∈ S, col o i) :
    (∑ i : V, ((∑ o ∈ S, col o i) - 3)) = 15 := by
  have whole : (∑ i : V, ∑ o ∈ S, col o i) = 78 := by
    rw [Finset.sum_comm]
    simp [fun o => (mass o).2, n]
  have split : (∑ i : V, ∑ o ∈ S, col o i) =
      ∑ i : V, (((∑ o ∈ S, col o i) - 3) + 3) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (Nat.sub_add_cancel (hc i)).symm
  rw [Finset.sum_add_distrib] at split
  have digits : (∑ _ : V, (3 : Nat)) = 63 := by decide +kernel
  rw [digits] at split
  omega
end PEqualNP.Outside.L_meta_9341.OvalCoupling

namespace PEqualNP.Outside.L_meta_9341.OvalCoupling
def covers (S : Finset Oval) := ∀ i j, incid i j = false →
    ∃ o ∈ S, row o i = 1 ∧ col o j = 1

theorem fiberLower (S : Finset Oval) (u : Oval → Nat) (v : Oval → V → Nat) (flag : V → Bool)
    (six : ∀ o, (∑ j : V, v o j) = 6)
    (sixteen : (∑ j : V, if flag j then 1 else 0 : Nat) = 16)
    (hit : ∀ j, flag j = true → ∃ o ∈ S, u o = 1 ∧ v o j = 1) : 3 ≤ ∑ o ∈ S, u o := by
  have localHit (j : V) : (if flag j then 1 else 0 : Nat) ≤ ∑ o ∈ S, u o * v o j := by
    cases hf : flag j with
    | false => simp
    | true =>
      obtain ⟨o,ho,hu,hv⟩ := hit j hf
      have step := Finset.single_le_sum (f := fun t : Oval => u t * v t j)
        (fun i (_ : i ∈ S) => Nat.zero_le _) ho
      simpa [hu,hv] using step
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => localHit j)
  rw [sixteen, Finset.sum_comm] at bound
  have eqn : (∑ o ∈ S, ∑ j : V, u o * v o j) = (∑ o ∈ S, u o) * 6 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.mul_sum, six o]
  rw [eqn] at bound
  omega

theorem lowerDegrees (S : Finset Oval) (h : covers S) :
    (∀ i, 3 ≤ ∑ o ∈ S, row o i) ∧ (∀ j, 3 ≤ ∑ o ∈ S, col o j) := by
  have sizes : ∀ i : V, (∑ j : V, if !(incid i j) then 1 else 0 : Nat) = 16 ∧
      (∑ j : V, if !(incid j i) then 1 else 0 : Nat) = 16 := by decide +kernel
  constructor
  · intro i
    apply fiberLower S (fun o => row o i) col (fun j => !(incid i j)) (fun o => (mass o).2) (sizes i).1
    intro j hj
    exact h i j (by simpa using hj)
  · intro j
    apply fiberLower S (fun o => col o j) row (fun i => !(incid i j)) (fun o => (mass o).1) (sizes j).2
    intro i hi
    obtain ⟨o,ho,x,y⟩ := h i j (by simpa using hi)
    exact ⟨o,ho,y,x⟩

theorem sixTight (d : V → Nat) (lo : ∀ i, 3 ≤ d i) (totalD : (∑ i : V, d i) = 78) :
    6 ≤ (Finset.univ.filter (fun i : V => d i = 3)).card := by
  have one (i : V) : 4 ≤ d i + (if d i = 3 then 1 else 0) := by
    have h := lo i
    split <;> omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun i _ => one i)
  have c : (∑ _ : V, (4 : Nat)) = 84 := by decide +kernel
  have ct : (∑ i : V, if d i = 3 then (1 : Nat) else 0) =
      (Finset.univ.filter (fun i : V => d i = 3)).card := by simp [Finset.sum_ite]
  rw [c,Finset.sum_add_distrib,totalD,ct] at sum
  omega

theorem physical (S : Finset Oval) (h : covers S) (hs : S.card = 13) :
    (∀ i, point i (down fun j => ∑ o ∈ S, col o j) + 2 * ((∑ o ∈ S, row o i) - 3) = 5 ∧
      (∑ o ∈ S, row o i) ≤ 5) ∧ (∑ i : V, ((∑ o ∈ S, col o i) - 3)) = 15 ∧
      6 ≤ (Finset.univ.filter (fun i : V => (∑ o ∈ S, row o i) = 3)).card := by
  obtain ⟨hr,hc⟩ := lowerDegrees S h
  refine ⟨centered S hs hr hc,total S hs hc,sixTight _ hr ?_⟩
  rw [Finset.sum_comm]
  simp [fun o => (mass o).1,hs]
end PEqualNP.Outside.L_meta_9341.OvalCoupling
