import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30840

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 5], [0, 13], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 1]]

def dom0 : List Nat := [1048564, 1048537, 1040378, 1048549, 1048553, 1048475, 1048382, 1048187, 1047806, 1047035, 1045502, 1042427, 1044474, 1023998, 999421, 950270, 851965, 655358, 262141, 524284]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 20, ∃ w < 20, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 20) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 20).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 15 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 20) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 20 ∧ s.testBit y = true}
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 15 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 93, 1040418, 0, 0), (0, 93, 1040386, 0, 0), (0, 8128, 1040447, 0, 0), (0, 8160, 1040415, 0, 0), (0, 8162, 1040413, 0, 0), (0, 32738, 1015837, 0, 0), (0, 73698, 974877, 0, 0), (0, 466914, 581661, 0, 0), (0, 794594, 253981, 0, 0), (0, 71, 1040384, 0, 0), (0, 99, 1048476, 0, 0), (0, 8155, 1040420, 0, 0), (0, 4032, 1044543, 0, 0), (0, 4064, 1044511, 0, 0), (0, 528320, 520255, 0, 0), (0, 4066, 1044509, 0, 0), (0, 28642, 1019933, 0, 0), (0, 69602, 978973, 0, 0), (0, 921536, 127039, 0, 0), (0, 71, 516096, 0, 0), (0, 99, 524188, 0, 0), (0, 8155, 516132, 0, 0), (0, 1984, 1046591, 0, 0), (0, 2016, 1046559, 0, 0), (0, 526272, 522303, 0, 0), (0, 2018, 1046557, 0, 0), (0, 26594, 1021981, 0, 0), (0, 67554, 981021, 0, 0), (0, 919488, 129087, 0, 0), (0, 71, 253952, 0, 0), (0, 99, 262044, 0, 0), (0, 8155, 253988, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 89, 1048486, 0, 0), (0, 121, 1048454, 0, 0), (0, 345, 1048230, 0, 0), (0, 1113, 1047462, 0, 0), (0, 4185, 1044390, 0, 0), (0, 131161, 917414, 0, 0), (0, 393305, 655270, 0, 0), (0, 524377, 524198, 0, 0), (0, 71, 130968, 0, 0), (0, 99, 130972, 0, 0), (0, 8155, 122916, 0, 0), (0, 473, 1048102, 0, 0), (0, 1881, 1046694, 0, 0), (0, 7257, 1041318, 0, 0), (0, 24774, 1023769, 0, 0), (0, 71, 65432, 0, 0), (0, 99, 65436, 0, 0), (0, 8155, 57380, 0, 0), (0, 230, 1048345, 0, 0), (0, 742, 1047833, 0, 0), (0, 2278, 1046297, 0, 0), (0, 4326, 1044249, 0, 0), (0, 786662, 261913, 0, 0), (0, 998, 1047577, 0, 0), (0, 3814, 1044761, 0, 0), (0, 65766, 982809, 0, 0), (0, 983270, 65305, 0, 0), (0, 960, 1047615, 0, 0), (0, 992, 1047583, 0, 0), (0, 525248, 523327, 0, 0), (0, 994, 1047581, 0, 0), (0, 25570, 1023005, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 66530, 982045, 0, 0), (0, 984034, 64541, 0, 0), (0, 73, 1048502, 0, 0), (0, 105, 1048470, 0, 0), (0, 329, 1048246, 0, 0), (0, 1097, 1047478, 0, 0), (0, 4169, 1044406, 0, 0), (0, 131145, 917430, 0, 0), (0, 393289, 655286, 0, 0), (0, 524361, 524214, 0, 0), (0, 457, 1048118, 0, 0), (0, 1865, 1046710, 0, 0), (0, 2034, 1046541, 0, 0), (0, 7241, 1041334, 0, 0), (0, 8178, 1040397, 0, 0), (0, 24774, 1023753, 0, 0), (0, 4082, 1044493, 0, 0), (0, 1010, 1047565, 0, 0), (0, 448, 1048127, 0, 0), (0, 480, 1048095, 0, 0), (0, 524736, 523839, 0, 0), (0, 482, 1048093, 0, 0), (0, 498, 1048077, 0, 0), (0, 25058, 1023517, 0, 0), (0, 66018, 982557, 0, 0), (0, 983522, 65053, 0, 0), (0, 65, 1048510, 0, 0), (0, 97, 1048478, 0, 0), (0, 321, 1048254, 0, 0), (0, 1089, 1047486, 0, 0), (0, 4161, 1044414, 0, 0), (0, 8257, 1040318, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 131137, 917438, 0, 0), (0, 393281, 655294, 0, 0), (0, 524353, 524222, 0, 0), (0, 449, 1048126, 0, 0), (0, 490, 1048085, 0, 0), (0, 1857, 1046718, 0, 0), (0, 2026, 1046549, 0, 0), (0, 1002, 1047573, 0, 0), (0, 7233, 1041342, 0, 0), (0, 8170, 1040405, 0, 0), (0, 4074, 1044501, 0, 0), (0, 93, 1048482, 0, 0), (0, 24774, 1023745, 0, 0), (0, 93, 1048450, 0, 0), (0, 24772, 1023803, 0, 0), (0, 25284, 1023291, 0, 0), (0, 26820, 1021755, 0, 0), (0, 28868, 1019707, 0, 0), (0, 549060, 499515, 0, 0), (0, 25540, 1023035, 0, 0), (0, 28356, 1020219, 0, 0), (0, 1007812, 40763, 0, 0), (0, 24697, 1023878, 0, 0), (0, 8388, 1040187, 0, 0), (0, 8900, 1039675, 0, 0), (0, 10436, 1038139, 0, 0), (0, 12484, 1036091, 0, 0), (0, 532676, 515899, 0, 0), (0, 9156, 1039419, 0, 0), (0, 11972, 1036603, 0, 0), (0, 991428, 57147, 0, 0), (0, 96, 1048479, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 524352, 524223, 0, 0), (0, 98, 1048477, 0, 0), (0, 106, 1048469, 0, 0), (0, 114, 1048461, 0, 0), (0, 24674, 1023901, 0, 0), (0, 65634, 982941, 0, 0), (0, 983138, 65437, 0, 0), (0, 192, 1048383, 0, 0), (0, 224, 1048351, 0, 0), (0, 524480, 524095, 0, 0), (0, 226, 1048349, 0, 0), (0, 234, 1048341, 0, 0), (0, 242, 1048333, 0, 0), (0, 24802, 1023773, 0, 0), (0, 65762, 982813, 0, 0), (0, 983266, 65309, 0, 0), (0, 220, 1048321, 0, 0), (0, 85, 1048490, 0, 0), (0, 220, 1048355, 0, 0), (0, 69, 1048506, 0, 0), (0, 206, 1048369, 0, 0), (0, 24653, 1023922, 0, 0), (0, 77, 1048498, 0, 0), (0, 212, 1048329, 0, 0), (2, 3, 77, 150, 151), (2, 14, 24653, 149, 152), (2, 2, 206, 148, 153), (2, 0, 69, 147, 154), (2, 5, 1048355, 146, 155), (2, 5, 1048490, 145, 156), (2, 0, 1048321, 144, 157), (0, 8281, 1040294, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8265, 1040310, 0, 0), (0, 16505, 1032070, 0, 0), (0, 8444, 1040129, 0, 0), (0, 8422, 1040153, 0, 0), (0, 8412, 1040163, 0, 0), (0, 8438, 1040137, 0, 0), (0, 8398, 1040177, 0, 0), (2, 13, 8438, 165, 166), (2, 3, 77, 150, 167), (2, 0, 69, 147, 168), (2, 5, 1040163, 164, 169), (2, 13, 8422, 163, 170), (2, 5, 1048490, 145, 171), (2, 0, 1040129, 162, 172), (2, 13, 1032070, 161, 173), (2, 3, 8265, 160, 174), (2, 4, 8281, 159, 175), (2, 2, 254, 158, 176), (2, 7, 983266, 143, 177), (2, 7, 65762, 142, 178), (2, 7, 24802, 141, 179), (2, 7, 242, 140, 180), (2, 7, 234, 139, 181), (2, 7, 226, 138, 182), (2, 7, 524480, 137, 183), (2, 7, 224, 136, 184), (2, 7, 192, 135, 185), (2, 6, 983138, 134, 186), (2, 6, 65634, 133, 187), (2, 6, 24674, 132, 188), (2, 6, 114, 131, 189), (2, 6, 106, 130, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 6, 98, 129, 191), (2, 6, 524352, 128, 192), (2, 6, 96, 127, 193), (2, 13, 991428, 126, 194), (2, 13, 11972, 125, 195), (2, 13, 9156, 124, 196), (2, 13, 532676, 123, 197), (2, 13, 12484, 122, 198), (2, 13, 10436, 121, 199), (2, 13, 8900, 120, 200), (2, 13, 8388, 119, 201), (2, 2, 1023878, 118, 202), (2, 14, 1007812, 117, 203), (2, 14, 28356, 116, 204), (2, 14, 25540, 115, 205), (2, 14, 549060, 114, 206), (2, 14, 28868, 113, 207), (2, 14, 26820, 112, 208), (2, 14, 25284, 111, 209), (2, 14, 24772, 110, 210), (2, 1, 1048450, 109, 211), (2, 0, 1023745, 108, 212), (2, 5, 1048482, 107, 213), (2, 11, 4074, 106, 214), (2, 12, 8170, 105, 215), (2, 0, 7233, 104, 216), (2, 9, 1002, 103, 217), (2, 10, 2026, 102, 218), (2, 0, 1857, 101, 219), (2, 8, 490, 100, 220), (2, 0, 449, 99, 221), (2, 0, 524353, 98, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 393281, 97, 223), (2, 0, 131137, 96, 224), (2, 0, 8257, 95, 225), (2, 0, 4161, 94, 226), (2, 0, 1089, 93, 227), (2, 0, 321, 92, 228), (2, 0, 97, 91, 229), (2, 0, 65, 90, 230), (2, 8, 983522, 89, 231), (2, 8, 66018, 88, 232), (2, 8, 25058, 87, 233), (2, 8, 498, 86, 234), (2, 8, 482, 85, 235), (2, 8, 524736, 84, 236), (2, 8, 480, 83, 237), (2, 8, 448, 82, 238), (2, 9, 1010, 81, 239), (2, 11, 4082, 80, 240), (2, 3, 1023753, 79, 241), (2, 12, 8178, 78, 242), (2, 3, 7241, 77, 243), (2, 10, 2034, 76, 244), (2, 3, 1865, 75, 245), (2, 3, 457, 74, 246), (2, 3, 524361, 73, 247), (2, 3, 393289, 72, 248), (2, 3, 131145, 71, 249), (2, 3, 4169, 70, 250), (2, 3, 1097, 69, 251), (2, 3, 329, 68, 252), (2, 3, 105, 67, 253), (2, 3, 73, 66, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 9, 984034, 65, 255), (2, 9, 66530, 64, 256), (2, 9, 25570, 63, 257), (2, 9, 994, 62, 258), (2, 9, 525248, 61, 259), (2, 9, 992, 60, 260), (2, 9, 960, 59, 261), (2, 2, 983270, 58, 262), (2, 2, 65766, 57, 263), (2, 2, 3814, 56, 264), (2, 2, 998, 55, 265), (2, 2, 786662, 54, 266), (2, 2, 4326, 53, 267), (2, 2, 2278, 52, 268), (2, 2, 742, 51, 269), (2, 2, 230, 50, 270), (2, 15, 57380, 49, 271), (2, 15, 65436, 48, 272), (2, 15, 65432, 47, 273), (2, 4, 1023769, 46, 274), (2, 4, 7257, 45, 275), (2, 4, 1881, 44, 276), (2, 4, 473, 43, 277), (2, 16, 122916, 42, 278), (2, 16, 130972, 41, 279), (2, 16, 130968, 40, 280), (2, 4, 524377, 39, 281), (2, 4, 393305, 38, 282), (2, 4, 131161, 37, 283), (2, 4, 4185, 36, 284), (2, 4, 1113, 35, 285), (2, 4, 345, 34, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 121, 33, 287), (2, 4, 89, 32, 288), (2, 17, 253988, 31, 289), (2, 17, 262044, 30, 290), (2, 17, 253952, 29, 291), (2, 10, 919488, 28, 292), (2, 10, 67554, 27, 293), (2, 10, 26594, 26, 294), (2, 10, 2018, 25, 295), (2, 10, 526272, 24, 296), (2, 10, 2016, 23, 297), (2, 10, 1984, 22, 298), (2, 18, 516132, 21, 299), (2, 18, 524188, 20, 300), (2, 18, 516096, 19, 301), (2, 11, 921536, 18, 302), (2, 11, 69602, 17, 303), (2, 11, 28642, 16, 304), (2, 11, 4066, 15, 305), (2, 11, 528320, 14, 306), (2, 11, 4064, 13, 307), (2, 11, 4032, 12, 308), (2, 19, 1040420, 11, 309), (2, 19, 1048476, 10, 310), (2, 19, 1040384, 9, 311), (2, 12, 794594, 8, 312), (2, 12, 466914, 7, 313), (2, 12, 73698, 6, 314), (2, 12, 32738, 5, 315), (2, 12, 8162, 4, 316), (2, 12, 8160, 3, 317), (2, 12, 8128, 2, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 1040386, 1, 319), (2, 5, 1040418, 0, 320)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 20) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 20) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 20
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
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 20) (hI : Inv m d)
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
    (List.range 20).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 20).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 20).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 20) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 20, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 20, (∀ w ∈ m x, w < 20 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 157 321 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 157 321 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30840

theorem PEqualNP.Outside.L_lib_30840 : let N : List (List ℕ) := [[1, 3], [2, 5], [0, 13], [1, 4], [1, 2], [2, 6], [0, 7], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 2], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 1]]
∀ M : List (List ℕ), M.length = 20 →
  (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30840.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
