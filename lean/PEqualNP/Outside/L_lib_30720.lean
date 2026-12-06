import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30720

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [10, 11, 20], [13, 14], [15, 16], [5, 6], [6, 18], [0, 19], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12, 20], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 16, 17], [4, 5, 17], [4, 5], [0, 6], [0, 1], [2, 3, 12]]

def dom0 : List Nat := [2096766, 1051648, 2072571, 1998839, 2097039, 1834911, 1572798, 770, 518, 2096633, 1054724, 4108, 2093043, 16408, 2080743, 196624, 131120, 1966031, 1834942, 1572860, 4108]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 0 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 21) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 21 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8597, 2088554, 0, 0), (0, 9109, 2088042, 0, 0), (0, 9621, 2087530, 0, 0), (0, 10645, 2086506, 0, 0), (0, 12693, 2084458, 0, 0), (0, 24981, 2072170, 0, 0), (0, 41365, 2055786, 0, 0), (0, 74133, 2023018, 0, 0), (0, 139669, 1957482, 0, 0), (0, 1057173, 1039978, 0, 0), (0, 16773, 2080378, 0, 0), (0, 24965, 2072186, 0, 0), (0, 25477, 2071674, 0, 0), (0, 25989, 2071162, 0, 0), (0, 27013, 2070138, 0, 0), (0, 29061, 2068090, 0, 0), (0, 1073541, 1023610, 0, 0), (0, 389, 2096762, 0, 0), (0, 901, 2096250, 0, 0), (0, 1413, 2095738, 0, 0), (0, 2437, 2094714, 0, 0), (0, 4485, 2092666, 0, 0), (0, 1048965, 1048186, 0, 0), (0, 641, 2096510, 0, 0), (0, 897, 2096254, 0, 0), (0, 65, 2097086, 0, 0), (0, 524289, 1572862, 0, 0), (0, 1834943, 262208, 0, 0), (0, 1294303, 262176, 0, 0), (0, 1097695, 458784, 0, 0), (0, 1130463, 426016, 0, 0), (0, 1060823, 512040, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1069015, 503848, 0, 0), (0, 10199, 1562664, 0, 0), (0, 11223, 1561640, 0, 0), (0, 685013, 1412138, 0, 0), (0, 684885, 1412266, 0, 0), (0, 684757, 1412394, 0, 0), (0, 684501, 1412650, 0, 0), (0, 160725, 1936426, 0, 0), (0, 1150955, 421908, 0, 0), (0, 1740747, 356404, 0, 0), (0, 1806283, 290868, 0, 0), (0, 1810379, 286772, 0, 0), (0, 1814475, 282676, 0, 0), (0, 1822667, 274484, 0, 0), (0, 1576907, 520244, 0, 0), (0, 1581003, 516148, 0, 0), (0, 1585099, 512052, 0, 0), (0, 1593291, 503860, 0, 0), (0, 1580995, 516156, 0, 0), (0, 961, 2096190, 0, 0), (0, 525249, 1571902, 0, 0), (0, 993, 2096158, 0, 0), (0, 197601, 1879070, 0, 0), (0, 164833, 1911838, 0, 0), (0, 97, 2097054, 0, 0), (0, 196705, 1879070, 0, 0), (0, 163937, 1911838, 0, 0), (0, 1818527, 262240, 0, 0), (0, 1621919, 458848, 0, 0), (0, 1654687, 426080, 0, 0), (0, 1228687, 344112, 0, 0), (0, 1806235, 290852, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1609627, 487460, 0, 0), (0, 1642395, 454692, 0, 0), (0, 1581011, 516140, 0, 0), (0, 1581043, 516108, 0, 0), (0, 1589203, 507948, 0, 0), (0, 8589, 2088562, 0, 0), (0, 1597379, 499772, 0, 0), (0, 1613779, 483372, 0, 0), (0, 57757, 2039394, 0, 0), (0, 1646547, 450604, 0, 0), (0, 1712083, 385068, 0, 0), (0, 172429, 1924722, 0, 0), (2, 12, 1712083, 74, 75), (2, 12, 1646547, 73, 76), (2, 4, 57757, 72, 77), (2, 12, 1613779, 71, 78), (2, 12, 1597379, 70, 79), (2, 3, 8589, 69, 80), (2, 12, 1589203, 68, 81), (2, 12, 1581043, 67, 82), (2, 12, 1581011, 66, 83), (2, 14, 454692, 65, 84), (2, 14, 487460, 64, 85), (2, 14, 290852, 63, 86), (2, 18, 344112, 62, 87), (0, 8629, 2088522, 0, 0), (0, 9141, 2088010, 0, 0), (0, 9653, 2087498, 0, 0), (0, 10677, 2086474, 0, 0), (0, 12725, 2084426, 0, 0), (0, 25013, 2072138, 0, 0), (0, 41397, 2055754, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 74165, 2022986, 0, 0), (0, 1057205, 1039946, 0, 0), (0, 1818543, 278608, 0, 0), (0, 1826735, 270416, 0, 0), (0, 1806251, 290900, 0, 0), (0, 757675, 1339476, 0, 0), (0, 759723, 1337428, 0, 0), (0, 756651, 1340500, 0, 0), (0, 1805483, 291668, 0, 0), (0, 532757, 1564394, 0, 0), (0, 1826091, 271060, 0, 0), (0, 532917, 1564234, 0, 0), (0, 549253, 1547898, 0, 0), (0, 524677, 1572474, 0, 0), (0, 1294239, 786528, 0, 0), (0, 1097631, 983136, 0, 0), (0, 1294255, 802896, 0, 0), (0, 1130399, 950368, 0, 0), (0, 1302447, 794704, 0, 0), (0, 1281963, 815188, 0, 0), (0, 233387, 1863764, 0, 0), (0, 235435, 1861716, 0, 0), (0, 232363, 1864788, 0, 0), (0, 1281195, 815956, 0, 0), (0, 1301803, 795348, 0, 0), (0, 1060759, 1036392, 0, 0), (0, 1060791, 1036360, 0, 0), (0, 250793, 1846358, 0, 0), (0, 1301417, 795734, 0, 0), (0, 1300393, 796758, 0, 0), (0, 242601, 1854550, 0, 0), (0, 1068935, 1028216, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1056739, 1040412, 0, 0), (0, 1220579, 876572, 0, 0), (0, 1122275, 974876, 0, 0), (0, 254909, 1842242, 0, 0), (0, 254893, 1842258, 0, 0), (0, 246701, 1850450, 0, 0), (0, 237997, 1859154, 0, 0), (2, 12, 1850450, 133, 134), (2, 12, 1842258, 132, 135), (2, 12, 1842242, 131, 136), (2, 12, 1122275, 130, 137), (2, 12, 1220579, 129, 138), (2, 12, 1056739, 128, 139), (2, 14, 1068935, 127, 140), (2, 9, 242601, 126, 141), (2, 9, 1300393, 125, 142), (2, 9, 1301417, 124, 143), (2, 9, 250793, 123, 144), (2, 5, 1060791, 122, 145), (2, 4, 1060759, 121, 146), (2, 19, 795348, 120, 147), (2, 19, 815956, 119, 148), (2, 19, 1864788, 118, 149), (2, 19, 1861716, 117, 150), (2, 19, 1863764, 116, 151), (2, 19, 815188, 115, 152), (2, 19, 794704, 114, 153), (2, 19, 950368, 113, 154), (2, 19, 802896, 112, 155), (2, 19, 983136, 111, 156), (2, 19, 786528, 110, 157), (2, 2, 524677, 109, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 549253, 108, 159), (2, 5, 532917, 107, 160), (2, 6, 271060, 106, 161), (2, 4, 532757, 105, 162), (2, 6, 291668, 104, 163), (2, 6, 1340500, 103, 164), (2, 6, 1337428, 102, 165), (2, 6, 1339476, 101, 166), (2, 6, 290900, 100, 167), (2, 6, 270416, 99, 168), (2, 6, 278608, 98, 169), (2, 5, 1057205, 97, 170), (2, 5, 74165, 96, 171), (2, 5, 41397, 95, 172), (2, 5, 25013, 94, 173), (2, 5, 12725, 93, 174), (2, 5, 10677, 92, 175), (2, 5, 9653, 91, 176), (2, 5, 9141, 90, 177), (2, 5, 8629, 89, 178), (2, 17, 201605, 88, 179), (2, 6, 426080, 61, 180), (2, 6, 458848, 60, 181), (2, 6, 262240, 59, 182), (2, 0, 163937, 58, 183), (2, 0, 196705, 57, 184), (2, 0, 97, 56, 185), (2, 9, 164833, 55, 186), (2, 9, 197601, 54, 187), (2, 9, 993, 53, 188), (2, 9, 525249, 52, 189), (2, 9, 961, 51, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 1580995, 50, 191), (2, 3, 1593291, 49, 192), (2, 3, 1585099, 48, 193), (2, 3, 1581003, 47, 194), (2, 3, 1576907, 46, 195), (2, 17, 1822667, 45, 196), (2, 17, 1814475, 44, 197), (2, 17, 1810379, 43, 198), (2, 17, 1806283, 42, 199), (2, 17, 1740747, 41, 200), (2, 4, 421908, 40, 201), (2, 18, 1936426, 39, 202), (2, 18, 1412650, 38, 203), (2, 18, 1412394, 37, 204), (2, 18, 1412266, 36, 205), (2, 18, 1412138, 35, 206), (2, 18, 1561640, 34, 207), (2, 18, 1562664, 33, 208), (2, 18, 503848, 32, 209), (2, 18, 512040, 31, 210), (2, 18, 426016, 30, 211), (2, 18, 458784, 29, 212), (2, 18, 262176, 28, 213), (2, 6, 262208, 27, 214), (2, 0, 524289, 26, 215), (2, 0, 65, 25, 216), (2, 9, 897, 24, 217), (2, 9, 641, 23, 218), (2, 2, 1048965, 22, 219), (2, 2, 4485, 21, 220), (2, 2, 2437, 20, 221), (2, 2, 1413, 19, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 901, 18, 223), (2, 2, 389, 17, 224), (2, 14, 1073541, 16, 225), (2, 14, 29061, 15, 226), (2, 14, 27013, 14, 227), (2, 14, 25989, 13, 228), (2, 14, 25477, 12, 229), (2, 14, 24965, 11, 230), (2, 14, 16773, 10, 231), (2, 4, 1057173, 9, 232), (2, 4, 139669, 8, 233), (2, 4, 74133, 7, 234), (2, 4, 41365, 6, 235), (2, 4, 24981, 5, 236), (2, 4, 12693, 4, 237), (2, 4, 10645, 3, 238), (2, 4, 9621, 2, 239), (2, 4, 9109, 1, 240), (2, 4, 8597, 0, 241)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 21) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 21) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 21
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 21) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 21).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 21).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 21).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 21) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 21, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 21, (∀ w ∈ m x, w < 21 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 110 242 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 110 242 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30720

theorem PEqualNP.Outside.L_lib_30720 : let N : List (List ℕ) := [[7, 8], [10, 11, 20], [13, 14], [15, 16], [5, 6], [6, 18], [0, 19], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12, 20], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 16, 17], [4, 5, 17], [4, 5], [0, 6], [0, 1], [2, 3, 12]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30720.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
