import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31069

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [0, 2], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 1]]

def dom0 : List Nat := [137438953460, 137438953464, 137438949370, 137438953445, 137438953419, 137438953373, 137438953275, 137438953085, 137438952699, 137438951933, 137438950395, 137438951417, 137438941182, 137438928893, 137438904318, 137438855165, 137438756862, 137438560253, 137438167038, 137437380605, 137435807742, 137432662013, 137426370558, 137413787645, 137388621822, 137338290173, 137237626878, 137036300285, 136633647102, 135828340733, 134217727998, 130996502525, 124554051582, 111669149693, 85899345918, 34359738365, 68719476732]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 37, ∃ w < 37, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 37) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 37).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 9 && b.testBit 16 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 37) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 37 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 37 ∧ s.testBit y = true}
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
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 9 < 37) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 16 < 37) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 515, 137438952956, 0, 0), (0, 515, 68719476220, 0, 0), (0, 515, 34359737852, 0, 0), (0, 515, 17179868668, 0, 0), (0, 12806, 137438937593, 0, 0), (0, 515, 8589934076, 0, 0), (0, 12806, 137438937337, 0, 0), (0, 515, 4294966780, 0, 0), (0, 12806, 137438937209, 0, 0), (0, 515, 2147483132, 0, 0), (0, 12806, 137438937145, 0, 0), (0, 515, 1073741308, 0, 0), (0, 12806, 137438937113, 0, 0), (0, 515, 536870396, 0, 0), (0, 12806, 137438937097, 0, 0), (0, 515, 268434940, 0, 0), (0, 12806, 137438937089, 0, 0), (0, 515, 134217212, 0, 0), (0, 515, 67108348, 0, 0), (0, 515, 33553916, 0, 0), (0, 515, 16776700, 0, 0), (0, 515, 8388092, 0, 0), (0, 515, 4193788, 0, 0), (0, 515, 2096636, 0, 0), (0, 515, 1048060, 0, 0), (0, 515, 523772, 0, 0), (0, 515, 261628, 0, 0), (0, 515, 130556, 0, 0), (0, 63236, 137438890235, 0, 0), (0, 63252, 137438890219, 0, 0), (0, 63300, 137438890171, 0, 0), (0, 65284, 137438888187, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68719539972, 68719413499, 0, 0), (0, 63260, 137438890211, 0, 0), (0, 65524, 137438887947, 0, 0), (0, 137438885636, 67835, 0, 0), (0, 30468, 137438923003, 0, 0), (0, 30484, 137438922987, 0, 0), (0, 30532, 137438922939, 0, 0), (0, 32516, 137438920955, 0, 0), (0, 68719507204, 68719446267, 0, 0), (0, 30492, 137438922979, 0, 0), (0, 32756, 137438920715, 0, 0), (0, 137438852868, 100603, 0, 0), (0, 14084, 137438939387, 0, 0), (0, 14100, 137438939371, 0, 0), (0, 14148, 137438939323, 0, 0), (0, 16132, 137438937339, 0, 0), (0, 68719490820, 68719462651, 0, 0), (0, 14108, 137438939363, 0, 0), (0, 16372, 137438937099, 0, 0), (0, 137438836484, 116987, 0, 0), (0, 5892, 137438947579, 0, 0), (0, 5908, 137438947563, 0, 0), (0, 5956, 137438947515, 0, 0), (0, 7940, 137438945531, 0, 0), (0, 68719482628, 68719470843, 0, 0), (0, 5916, 137438947555, 0, 0), (0, 6004, 137438947467, 0, 0), (0, 6084, 137438947387, 0, 0), (0, 137438828292, 125179, 0, 0), (0, 1796, 137438951675, 0, 0), (0, 1812, 137438951659, 0, 0), (0, 1860, 137438951611, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3844, 137438949627, 0, 0), (0, 68719478532, 68719474939, 0, 0), (0, 1820, 137438951651, 0, 0), (0, 1908, 137438951563, 0, 0), (0, 1988, 137438951483, 0, 0), (0, 137438824196, 129275, 0, 0), (0, 3584, 137438949887, 0, 0), (0, 3840, 137438949631, 0, 0), (0, 68719480320, 68719473151, 0, 0), (0, 4089, 137438949382, 0, 0), (0, 8185, 137438945286, 0, 0), (0, 20473, 137438932998, 0, 0), (0, 36857, 137438916614, 0, 0), (0, 137438825984, 127487, 0, 0), (0, 514, 137438952957, 0, 0), (0, 546, 137438952925, 0, 0), (0, 642, 137438952829, 0, 0), (0, 898, 137438952573, 0, 0), (0, 2562, 137438950909, 0, 0), (0, 8706, 137438944765, 0, 0), (0, 33282, 137438920189, 0, 0), (0, 131586, 137438821885, 0, 0), (0, 524802, 137438428669, 0, 0), (0, 2097666, 137436855805, 0, 0), (0, 8389122, 137430564349, 0, 0), (0, 33554946, 137405398525, 0, 0), (0, 134218242, 137304735229, 0, 0), (0, 536871426, 136902082045, 0, 0), (0, 2147484162, 135291469309, 0, 0), (0, 8589935106, 128849018365, 0, 0), (0, 34359738882, 103079214589, 0, 0), (0, 103079215618, 34359737853, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 738, 137438952733, 0, 0), (0, 3586, 137438949885, 0, 0), (0, 1797, 137438951674, 0, 0), (0, 1861, 137438951610, 0, 0), (0, 3845, 137438949626, 0, 0), (0, 1989, 137438951482, 0, 0), (0, 522, 137438952949, 0, 0), (0, 1805, 137438951666, 0, 0), (0, 1869, 137438951602, 0, 0), (0, 3853, 137438949618, 0, 0), (0, 1997, 137438951474, 0, 0), (0, 12802, 137438940669, 0, 0), (0, 5901, 137438947570, 0, 0), (0, 5893, 137438947578, 0, 0), (0, 57858, 137438895613, 0, 0), (0, 30477, 137438922994, 0, 0), (0, 30469, 137438923002, 0, 0), (0, 1645, 137438951570, 0, 0), (0, 918018, 137438035453, 0, 0), (0, 3670530, 137435282941, 0, 0), (0, 14680578, 137424272893, 0, 0), (0, 58720770, 137380232701, 0, 0), (0, 234881538, 137204071933, 0, 0), (0, 939524610, 136499428861, 0, 0), (0, 3758096898, 133680856573, 0, 0), (0, 135291470338, 2147483133, 0, 0), (0, 1653, 137438951562, 0, 0), (0, 530, 137438952941, 0, 0), (0, 914, 137438952557, 0, 0), (0, 3602, 137438949869, 0, 0), (0, 722, 137438952749, 0, 0), (0, 1837, 137438951634, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 594, 137438952877, 0, 0), (0, 2642, 137438950829, 0, 0), (0, 8786, 137438944685, 0, 0), (0, 3666, 137438949805, 0, 0), (0, 12882, 137438940589, 0, 0), (0, 850, 137438952621, 0, 0), (0, 1709, 137438951762, 0, 0), (0, 12886, 137438940585, 0, 0), (0, 11953, 137438941518, 0, 0), (0, 4694, 137438948777, 0, 0), (0, 37462, 137438916009, 0, 0), (0, 28337, 137438925134, 0, 0), (0, 53846, 137438899625, 0, 0), (0, 44721, 137438908750, 0, 0), (2, 13, 137438899625, 140, 141), (2, 12, 137438925134, 139, 142), (2, 12, 37462, 138, 143), (2, 12, 4694, 137, 144), (2, 13, 11953, 136, 145), (2, 11, 137438940585, 135, 146), (2, 8, 137438951762, 134, 147), (2, 7, 137438952621, 133, 148), (2, 6, 12882, 132, 149), (2, 6, 3666, 131, 150), (2, 6, 8786, 130, 151), (2, 6, 2642, 129, 152), (2, 6, 594, 128, 153), (2, 5, 1837, 127, 154), (2, 5, 137438952749, 126, 155), (2, 4, 3602, 125, 156), (2, 4, 914, 124, 157), (2, 4, 530, 123, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 137438951562, 122, 159), (2, 1, 135291470338, 121, 160), (2, 1, 3758096898, 120, 161), (2, 1, 939524610, 119, 162), (2, 1, 234881538, 118, 163), (2, 1, 58720770, 117, 164), (2, 1, 14680578, 116, 165), (2, 1, 3670530, 115, 166), (2, 1, 918018, 114, 167), (2, 4, 137438951570, 113, 168), (2, 0, 30469, 112, 169), (2, 3, 30477, 111, 170), (2, 1, 57858, 110, 171), (2, 0, 5893, 109, 172), (2, 3, 5901, 108, 173), (2, 1, 12802, 107, 174), (2, 3, 1997, 106, 175), (2, 3, 3853, 105, 176), (2, 3, 1869, 104, 177), (2, 3, 1805, 103, 178), (2, 1, 522, 102, 179), (2, 0, 1989, 101, 180), (2, 0, 3845, 100, 181), (2, 0, 1861, 99, 182), (2, 0, 1797, 98, 183), (2, 1, 3586, 97, 184), (2, 1, 738, 96, 185), (2, 1, 103079215618, 95, 186), (2, 1, 34359738882, 94, 187), (2, 1, 8589935106, 93, 188), (2, 1, 2147484162, 92, 189), (2, 1, 536871426, 91, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 134218242, 90, 191), (2, 1, 33554946, 89, 192), (2, 1, 8389122, 88, 193), (2, 1, 2097666, 87, 194), (2, 1, 524802, 86, 195), (2, 1, 131586, 85, 196), (2, 1, 33282, 84, 197), (2, 1, 8706, 83, 198), (2, 1, 2562, 82, 199), (2, 1, 898, 81, 200), (2, 1, 642, 80, 201), (2, 1, 546, 79, 202), (2, 1, 514, 78, 203), (2, 11, 137438825984, 77, 204), (2, 11, 36857, 76, 205), (2, 11, 20473, 75, 206), (2, 11, 8185, 74, 207), (2, 11, 4089, 73, 208), (2, 11, 68719480320, 72, 209), (2, 11, 3840, 71, 210), (2, 11, 3584, 70, 211), (2, 2, 137438824196, 69, 212), (2, 2, 1988, 68, 213), (2, 2, 1908, 67, 214), (2, 2, 1820, 66, 215), (2, 2, 68719478532, 65, 216), (2, 2, 3844, 64, 217), (2, 2, 1860, 63, 218), (2, 2, 1812, 62, 219), (2, 2, 1796, 61, 220), (2, 12, 137438828292, 60, 221), (2, 12, 6084, 59, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 6004, 58, 223), (2, 12, 5916, 57, 224), (2, 12, 68719482628, 56, 225), (2, 12, 7940, 55, 226), (2, 12, 5956, 54, 227), (2, 12, 5908, 53, 228), (2, 12, 5892, 52, 229), (2, 13, 137438836484, 51, 230), (2, 13, 16372, 50, 231), (2, 13, 14108, 49, 232), (2, 13, 68719490820, 48, 233), (2, 13, 16132, 47, 234), (2, 13, 14148, 46, 235), (2, 13, 14100, 45, 236), (2, 13, 14084, 44, 237), (2, 14, 137438852868, 43, 238), (2, 14, 32756, 42, 239), (2, 14, 30492, 41, 240), (2, 14, 68719507204, 40, 241), (2, 14, 32516, 39, 242), (2, 14, 30532, 38, 243), (2, 14, 30484, 37, 244), (2, 14, 30468, 36, 245), (2, 15, 137438885636, 35, 246), (2, 15, 65524, 34, 247), (2, 15, 63260, 33, 248), (2, 15, 68719539972, 32, 249), (2, 15, 65284, 31, 250), (2, 15, 63300, 30, 251), (2, 15, 63252, 29, 252), (2, 15, 63236, 28, 253), (2, 16, 130556, 27, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 261628, 26, 255), (2, 18, 523772, 25, 256), (2, 19, 1048060, 24, 257), (2, 20, 2096636, 23, 258), (2, 21, 4193788, 22, 259), (2, 22, 8388092, 21, 260), (2, 23, 16776700, 20, 261), (2, 24, 33553916, 19, 262), (2, 25, 67108348, 18, 263), (2, 26, 134217212, 17, 264), (2, 0, 137438937089, 16, 265), (2, 27, 268434940, 15, 266), (2, 3, 137438937097, 14, 267), (2, 28, 536870396, 13, 268), (2, 4, 137438937113, 12, 269), (2, 29, 1073741308, 11, 270), (2, 5, 137438937145, 10, 271), (2, 30, 2147483132, 9, 272), (2, 6, 137438937209, 8, 273), (2, 31, 4294966780, 7, 274), (2, 7, 137438937337, 6, 275), (2, 32, 8589934076, 5, 276), (2, 8, 137438937593, 4, 277), (2, 33, 17179868668, 3, 278), (2, 34, 34359737852, 2, 279), (2, 35, 68719476220, 1, 280), (2, 36, 137438952956, 0, 281)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 37) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 37) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 37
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
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 37) (hI : Inv m d)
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
    (List.range 37).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 37).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 37).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 37) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 37, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 37, (∀ w ∈ m x, w < 37 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 143 282 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 37, (∀ w ∈ m v, w < 37 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 37, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 143 282 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31069

theorem PEqualNP.Outside.L_lib_31069 : let N : List (List ℕ) := [[1, 3], [0, 2], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31069.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
