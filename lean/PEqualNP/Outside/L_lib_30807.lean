import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30807

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 11], [3, 14], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 19], [0, 10], [0, 20], [2, 12], [3, 13], [2, 3], [3, 4], [5, 6], [8, 17], [9, 18], [8, 9], [9, 10], [0, 1]]

def dom0 : List Nat := [2097144, 2095097, 2080755, 2097095, 2064335, 2096927, 2096703, 2031231, 1572095, 2095614, 1047550, 2091003, 2084855, 2088947, 2080743, 2064287, 1900287, 1703423, 1834239, 1571327, 1048572]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 21, ∃ w < 21, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 21) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 21).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 213749, 1850634, 0, 0), (0, 213685, 1883466, 0, 0), (0, 197373, 1850626, 0, 0), (0, 1621362, 475789, 0, 0), (0, 1637714, 459437, 0, 0), (0, 197373, 1842434, 0, 0), (0, 1613170, 483981, 0, 0), (0, 1629522, 467629, 0, 0), (0, 1580538, 483845, 0, 0), (0, 1580410, 483973, 0, 0), (0, 1613146, 484005, 0, 0), (0, 1580538, 467461, 0, 0), (0, 1580410, 467589, 0, 0), (0, 1613146, 467621, 0, 0), (0, 197373, 1838338, 0, 0), (0, 1609074, 488077, 0, 0), (0, 1625426, 471725, 0, 0), (0, 197373, 1836290, 0, 0), (0, 1607026, 490125, 0, 0), (0, 1623378, 473773, 0, 0), (0, 196792, 1900359, 0, 0), (0, 1613310, 459265, 0, 0), (0, 1613182, 467585, 0, 0), (0, 1574270, 473729, 0, 0), (0, 197305, 1899846, 0, 0), (0, 1621334, 475817, 0, 0), (0, 227518, 1869633, 0, 0), (0, 33136, 2064015, 0, 0), (0, 209659, 262400, 0, 0), (0, 49532, 2047619, 0, 0), (0, 49493, 2047658, 0, 0), (0, 51540, 2045611, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 57684, 2039467, 0, 0), (0, 65720, 2031431, 0, 0), (0, 96446, 2000705, 0, 0), (0, 209659, 1836288, 0, 0), (0, 1607024, 490127, 0, 0), (0, 1623420, 473731, 0, 0), (0, 49495, 2047656, 0, 0), (0, 1625428, 471723, 0, 0), (0, 1631572, 465579, 0, 0), (0, 32880, 2064271, 0, 0), (0, 49276, 2047875, 0, 0), (0, 49239, 2047912, 0, 0), (0, 49749, 2047402, 0, 0), (0, 51284, 2045867, 0, 0), (0, 57428, 2039723, 0, 0), (0, 246357, 1850794, 0, 0), (0, 574037, 1523114, 0, 0), (0, 184, 2096967, 0, 0), (0, 30910, 2066241, 0, 0), (0, 1607153, 459264, 0, 0), (0, 1607025, 459392, 0, 0), (0, 197304, 1899847, 0, 0), (0, 228030, 1869121, 0, 0), (0, 574807, 1522344, 0, 0), (0, 1277119, 820032, 0, 0), (0, 1146047, 951104, 0, 0), (0, 1080511, 1016640, 0, 0), (0, 209659, 787712, 0, 0), (0, 558448, 1538703, 0, 0), (0, 574844, 1522307, 0, 0), (0, 1097813, 999338, 0, 0), (0, 1098069, 999082, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 576852, 1520299, 0, 0), (0, 582996, 1514155, 0, 0), (0, 558064, 458752, 0, 0), (0, 557936, 458880, 0, 0), (0, 557904, 1539247, 0, 0), (0, 50005, 2047146, 0, 0), (0, 209659, 786688, 0, 0), (0, 1833471, 263680, 0, 0), (0, 761338, 1311233, 0, 0), (0, 761338, 1335813, 0, 0), (0, 761338, 1319429, 0, 0), (0, 557424, 1539727, 0, 0), (0, 573820, 1523331, 0, 0), (0, 573783, 1523368, 0, 0), (0, 50773, 2046378, 0, 0), (0, 1817082, 263681, 0, 0), (0, 204474, 1868097, 0, 0), (0, 768504, 1312256, 0, 0), (0, 1807864, 264707, 0, 0), (0, 575828, 1521323, 0, 0), (0, 581972, 1515179, 0, 0), (0, 758264, 1338887, 0, 0), (0, 758264, 1322503, 0, 0), (0, 758264, 1312259, 0, 0), (0, 24, 2097127, 0, 0), (0, 16400, 2080751, 0, 0), (0, 1080351, 1016800, 0, 0), (0, 213653, 1883498, 0, 0), (0, 541207, 1555944, 0, 0), (0, 48, 2097103, 0, 0), (0, 56, 2097095, 0, 0), (0, 16444, 2080707, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32816, 2064335, 0, 0), (0, 32976, 2064175, 0, 0), (0, 98640, 1998511, 0, 0), (0, 1080383, 1016768, 0, 0), (0, 246485, 1850666, 0, 0), (0, 197183, 295360, 0, 0), (0, 197183, 819648, 0, 0), (0, 197183, 1869248, 0, 0), (0, 197183, 820672, 0, 0), (0, 197181, 1871298, 0, 0), (0, 197181, 1899970, 0, 0), (0, 1574334, 506433, 0, 0), (0, 55422, 2041729, 0, 0), (0, 721713, 294976, 0, 0), (0, 260350, 1836801, 0, 0), (0, 734650, 1362501, 0, 0), (0, 98552, 1998599, 0, 0), (0, 229944, 1867207, 0, 0), (0, 230136, 1867015, 0, 0), (0, 734650, 1346117, 0, 0), (0, 197181, 1869250, 0, 0), (0, 197181, 1891778, 0, 0), (0, 213557, 1883594, 0, 0), (0, 32784, 2064367, 0, 0), (0, 32792, 2064359, 0, 0), (0, 49168, 2047983, 0, 0), (0, 1113119, 984032, 0, 0), (0, 246421, 1850730, 0, 0), (0, 573975, 1523176, 0, 0), (0, 1054206, 991745, 0, 0), (0, 5625, 983552, 0, 0), (0, 751870, 1345281, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 210426, 1853957, 0, 0), (0, 1670399, 426752, 0, 0), (0, 688464, 1408687, 0, 0), (0, 594424, 1443328, 0, 0), (0, 210426, 1837573, 0, 0), (0, 1604863, 492288, 0, 0), (0, 622928, 1474223, 0, 0), (0, 1248827, 848324, 0, 0), (0, 528888, 1519107, 0, 0), (2, 11, 1248827, 135, 136), (2, 19, 622928, 134, 137), (2, 7, 1604863, 133, 138), (2, 2, 1837573, 132, 139), (2, 20, 1443328, 131, 140), (2, 19, 688464, 130, 141), (2, 16, 1670399, 129, 142), (2, 14, 1853957, 128, 143), (2, 17, 751870, 127, 144), (2, 9, 983552, 126, 145), (2, 0, 991745, 125, 146), (0, 1670911, 426240, 0, 0), (0, 164176, 1932975, 0, 0), (0, 725240, 1345281, 0, 0), (0, 725240, 295680, 0, 0), (0, 1605375, 491776, 0, 0), (0, 1605183, 491968, 0, 0), (0, 725048, 1372103, 0, 0), (2, 11, 1248827, 135, 136), (2, 19, 622928, 134, 155), (2, 19, 688464, 130, 156), (2, 14, 1372103, 154, 157), (2, 5, 1605183, 153, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 1605375, 152, 159), (2, 9, 295680, 151, 160), (2, 0, 1345281, 150, 161), (2, 17, 164176, 149, 162), (2, 16, 1670911, 148, 163), (2, 8, 1113599, 147, 164), (2, 15, 573975, 124, 165), (2, 15, 246421, 123, 166), (2, 15, 1113119, 122, 167), (2, 15, 49168, 121, 168), (2, 15, 32792, 120, 169), (2, 15, 32784, 119, 170), (2, 3, 1883594, 118, 171), (2, 12, 1891778, 117, 172), (2, 1, 1869250, 116, 173), (2, 2, 1346117, 115, 174), (2, 9, 230136, 114, 175), (2, 9, 229944, 113, 176), (2, 16, 98552, 112, 177), (2, 14, 1362501, 111, 178), (2, 17, 260350, 110, 179), (2, 18, 294976, 109, 180), (2, 6, 55422, 108, 181), (2, 0, 506433, 107, 182), (2, 13, 1899970, 106, 183), (2, 11, 1871298, 105, 184), (2, 10, 820672, 104, 185), (2, 20, 1869248, 103, 186), (2, 19, 819648, 102, 187), (2, 8, 295360, 101, 188), (2, 5, 1850666, 100, 189), (2, 5, 1080383, 99, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 98640, 98, 191), (2, 7, 32976, 97, 192), (2, 5, 32816, 96, 193), (2, 5, 16444, 95, 194), (2, 5, 56, 94, 195), (2, 5, 48, 93, 196), (2, 4, 541207, 92, 197), (2, 4, 213653, 91, 198), (2, 4, 1080351, 90, 199), (2, 4, 16400, 89, 200), (2, 4, 24, 88, 201), (2, 1, 1312259, 87, 202), (2, 2, 1322503, 86, 203), (2, 14, 1338887, 85, 204), (2, 19, 581972, 84, 205), (2, 19, 575828, 83, 206), (2, 11, 264707, 82, 207), (2, 20, 1312256, 81, 208), (2, 19, 1868097, 80, 209), (2, 0, 263681, 79, 210), (2, 6, 50773, 78, 211), (2, 19, 573783, 77, 212), (2, 19, 573820, 76, 213), (2, 19, 557424, 75, 214), (2, 2, 1319429, 74, 215), (2, 14, 1335813, 73, 216), (2, 0, 1311233, 72, 217), (2, 10, 263680, 71, 218), (2, 19, 786688, 70, 219), (2, 18, 2047146, 69, 220), (2, 18, 1539247, 68, 221), (2, 18, 458880, 67, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 18, 458752, 66, 223), (2, 10, 582996, 65, 224), (2, 10, 576852, 64, 225), (2, 8, 1098069, 63, 226), (2, 6, 1097813, 62, 227), (2, 10, 574844, 61, 228), (2, 10, 558448, 60, 229), (2, 10, 787712, 59, 230), (2, 7, 1080511, 58, 231), (2, 16, 1146047, 57, 232), (2, 17, 1277119, 56, 233), (2, 9, 1522344, 55, 234), (2, 9, 228030, 54, 235), (2, 9, 197304, 53, 236), (2, 9, 459392, 52, 237), (2, 9, 459264, 51, 238), (2, 7, 30910, 50, 239), (2, 7, 184, 49, 240), (2, 6, 574037, 48, 241), (2, 6, 246357, 47, 242), (2, 6, 57428, 46, 243), (2, 6, 51284, 45, 244), (2, 6, 49749, 44, 245), (2, 6, 49239, 43, 246), (2, 6, 49276, 42, 247), (2, 6, 32880, 41, 248), (2, 20, 1631572, 40, 249), (2, 20, 1625428, 39, 250), (2, 8, 49495, 38, 251), (2, 20, 1623420, 37, 252), (2, 20, 1607024, 36, 253), (2, 20, 1836288, 35, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 16, 96446, 34, 255), (2, 16, 65720, 33, 256), (2, 8, 57684, 32, 257), (2, 8, 51540, 31, 258), (2, 8, 49493, 30, 259), (2, 8, 49532, 29, 260), (2, 8, 262400, 28, 261), (2, 8, 33136, 27, 262), (2, 17, 227518, 26, 263), (2, 0, 475817, 25, 264), (2, 0, 197305, 24, 265), (2, 0, 473729, 23, 266), (2, 0, 467585, 22, 267), (2, 0, 459265, 21, 268), (2, 17, 196792, 20, 269), (2, 1, 1623378, 19, 270), (2, 1, 1607026, 18, 271), (2, 1, 1836290, 17, 272), (2, 11, 1625426, 16, 273), (2, 11, 1609074, 15, 274), (2, 11, 1838338, 14, 275), (2, 2, 467621, 13, 276), (2, 2, 467589, 12, 277), (2, 2, 467461, 11, 278), (2, 14, 484005, 10, 279), (2, 14, 483973, 9, 280), (2, 14, 483845, 8, 281), (2, 12, 1629522, 7, 282), (2, 12, 1613170, 6, 283), (2, 12, 1842434, 5, 284), (2, 13, 1637714, 4, 285), (2, 13, 1621362, 3, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 1850626, 2, 287), (2, 3, 1883466, 1, 288), (2, 3, 1850634, 0, 289)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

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
private theorem cert_dom : checkD 139 290 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 139 290 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30807

theorem PEqualNP.Outside.L_lib_30807 : let N : List (List ℕ) := [[1, 2], [2, 11], [3, 14], [4, 5], [5, 15], [6, 7], [7, 8], [8, 16], [9, 19], [0, 10], [0, 20], [2, 12], [3, 13], [2, 3], [3, 4], [5, 6], [8, 17], [9, 18], [8, 9], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 21 →
  (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30807.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
