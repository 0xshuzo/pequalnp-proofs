import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31062

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 28], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]

def dom0 : List Nat := [68719476724, 68719476601, 68451041274, 68719476709, 68719476683, 68719476637, 68719476665, 68719476347, 68719475966, 68719475195, 68719473662, 68719470587, 68719464446, 68719452155, 68719427582, 68719378427, 68719280126, 68719083515, 68718690302, 68717903867, 68716331006, 68713185275, 68706893822, 68694310907, 68669145086, 68618813435, 68518150142, 68585259002, 67914170366, 67108863997, 65498251262, 62277025789, 55834574846, 42949672957, 17179869182, 34359738364]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 36, ∃ w < 36, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 36) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 36).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 7 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 36) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 36 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 36 ∧ s.testBit y = true}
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 7 < 36) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 36) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 387, 68719476348, 0, 0), (0, 805306502, 67914170233, 0, 0), (0, 505, 68719476230, 0, 0), (0, 387, 34359737980, 0, 0), (0, 805306502, 67914170169, 0, 0), (0, 441, 68719476294, 0, 0), (0, 387, 17179868796, 0, 0), (0, 805306502, 67914170137, 0, 0), (0, 409, 68719476326, 0, 0), (0, 387, 8589934204, 0, 0), (0, 805306502, 67914170121, 0, 0), (0, 393, 68719476342, 0, 0), (0, 387, 4294966908, 0, 0), (0, 805306502, 67914170113, 0, 0), (0, 385, 68719476350, 0, 0), (0, 387, 2147483260, 0, 0), (0, 387, 1073741436, 0, 0), (0, 387, 536870524, 0, 0), (0, 68451042180, 268434555, 0, 0), (0, 135, 268435200, 0, 0), (0, 157, 68719476578, 0, 0), (0, 135, 134217472, 0, 0), (0, 157, 68585258850, 0, 0), (0, 135, 67108608, 0, 0), (0, 157, 68518149986, 0, 0), (0, 135, 33554176, 0, 0), (0, 157, 68484595554, 0, 0), (0, 135, 16776960, 0, 0), (0, 157, 68467818338, 0, 0), (0, 135, 8388352, 0, 0), (0, 157, 68459429730, 0, 0), (0, 135, 4194048, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 157, 68455235426, 0, 0), (0, 135, 2096896, 0, 0), (0, 157, 68453138274, 0, 0), (0, 135, 1048320, 0, 0), (0, 157, 68452089698, 0, 0), (0, 135, 524032, 0, 0), (0, 157, 68451565410, 0, 0), (0, 130944, 68719345791, 0, 0), (0, 130946, 68719345789, 0, 0), (0, 34359869312, 34359607423, 0, 0), (0, 130954, 68719345781, 0, 0), (0, 68451172336, 268304399, 0, 0), (0, 68719345656, 131079, 0, 0), (0, 135, 261888, 0, 0), (0, 157, 68451303266, 0, 0), (0, 65408, 68719411327, 0, 0), (0, 65410, 68719411325, 0, 0), (0, 34359803776, 34359672959, 0, 0), (0, 65418, 68719411317, 0, 0), (0, 68451106800, 268369935, 0, 0), (0, 68719280120, 196615, 0, 0), (0, 32640, 68719444095, 0, 0), (0, 32642, 68719444093, 0, 0), (0, 34359771008, 34359705727, 0, 0), (0, 32650, 68719444085, 0, 0), (0, 68451074032, 268402703, 0, 0), (0, 68719247352, 229383, 0, 0), (0, 16256, 68719460479, 0, 0), (0, 16258, 68719460477, 0, 0), (0, 34359754624, 34359722111, 0, 0), (0, 16266, 68719460469, 0, 0), (0, 68451057648, 268419087, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 68719230968, 245767, 0, 0), (0, 8064, 68719468671, 0, 0), (0, 8066, 68719468669, 0, 0), (0, 34359746432, 34359730303, 0, 0), (0, 8074, 68719468661, 0, 0), (0, 68451049456, 268427279, 0, 0), (0, 68719222776, 253959, 0, 0), (0, 3968, 68719472767, 0, 0), (0, 3970, 68719472765, 0, 0), (0, 34359742336, 34359734399, 0, 0), (0, 3978, 68719472757, 0, 0), (0, 68451045360, 268431375, 0, 0), (0, 68719218680, 258055, 0, 0), (0, 1920, 68719474815, 0, 0), (0, 1922, 68719474813, 0, 0), (0, 34359740288, 34359736447, 0, 0), (0, 1930, 68719474805, 0, 0), (0, 68451043312, 268433423, 0, 0), (0, 68719216632, 260103, 0, 0), (0, 896, 68719475839, 0, 0), (0, 898, 68719475837, 0, 0), (0, 34359739264, 34359737471, 0, 0), (0, 906, 68719475829, 0, 0), (0, 68451042288, 268434447, 0, 0), (0, 68719215608, 261127, 0, 0), (0, 132, 68719476603, 0, 0), (0, 134, 68719476601, 0, 0), (0, 148, 68719476587, 0, 0), (0, 196, 68719476539, 0, 0), (0, 646, 68719476089, 0, 0), (0, 2180, 68719474555, 0, 0), (0, 8324, 68719468411, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32900, 68719443835, 0, 0), (0, 65668, 68719411067, 0, 0), (0, 524420, 68718952315, 0, 0), (0, 2097284, 68717379451, 0, 0), (0, 8388740, 68711087995, 0, 0), (0, 33554564, 68685922171, 0, 0), (0, 134217860, 68585258875, 0, 0), (0, 156, 68719476579, 0, 0), (0, 244, 68719476491, 0, 0), (0, 902, 68719475833, 0, 0), (0, 268435961, 68451040774, 0, 0), (0, 268435897, 68451040838, 0, 0), (0, 268435865, 68451040870, 0, 0), (0, 268435849, 68451040886, 0, 0), (0, 268435841, 68451040894, 0, 0), (0, 268435590, 68451041145, 0, 0), (0, 268436358, 68451040377, 0, 0), (0, 2415919238, 66303557497, 0, 0), (0, 15300821126, 53418655609, 0, 0), (0, 26038240134, 42681236601, 0, 0), (0, 34628174726, 34091302009, 0, 0), (0, 3489661062, 65229815673, 0, 0), (0, 536871417, 68182605318, 0, 0), (0, 1342177414, 67377299321, 0, 0), (0, 1342178182, 67377298553, 0, 0), (0, 9932112006, 58787364729, 0, 0), (0, 27111981958, 41607494777, 0, 0), (0, 35701916550, 33017560185, 0, 0), (0, 14227079302, 54492397433, 0, 0), (0, 2684355065, 66035121670, 0, 0), (0, 5637144710, 63082332025, 0, 0), (0, 5637145478, 63082331257, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 39996883846, 28722592889, 0, 0), (0, 22817014662, 45902462073, 0, 0), (0, 11274289657, 57445187078, 0, 0), (2, 33, 45902462073, 129, 130), (2, 32, 39996883846, 128, 131), (2, 32, 5637145478, 127, 132), (2, 32, 5637144710, 126, 133), (2, 31, 2684355065, 125, 134), (2, 31, 54492397433, 124, 135), (2, 30, 35701916550, 123, 136), (2, 30, 27111981958, 122, 137), (2, 30, 9932112006, 121, 138), (2, 30, 1342178182, 120, 139), (2, 30, 1342177414, 119, 140), (2, 29, 536871417, 118, 141), (2, 29, 65229815673, 117, 142), (2, 28, 34628174726, 116, 143), (2, 28, 26038240134, 115, 144), (2, 28, 15300821126, 114, 145), (2, 28, 2415919238, 113, 146), (2, 28, 268436358, 112, 147), (2, 28, 268435590, 111, 148), (2, 0, 268435841, 110, 149), (2, 3, 268435849, 109, 150), (2, 4, 268435865, 108, 151), (2, 5, 268435897, 107, 152), (2, 6, 268435961, 106, 153), (2, 2, 902, 105, 154), (2, 2, 244, 104, 155), (2, 2, 156, 103, 156), (2, 2, 134217860, 102, 157), (2, 2, 33554564, 101, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 8388740, 100, 159), (2, 2, 2097284, 99, 160), (2, 2, 524420, 98, 161), (2, 2, 65668, 97, 162), (2, 2, 32900, 96, 163), (2, 2, 8324, 95, 164), (2, 2, 2180, 94, 165), (2, 2, 646, 93, 166), (2, 2, 196, 92, 167), (2, 2, 148, 91, 168), (2, 2, 134, 90, 169), (2, 2, 132, 89, 170), (2, 9, 68719215608, 88, 171), (2, 9, 68451042288, 87, 172), (2, 9, 906, 86, 173), (2, 9, 34359739264, 85, 174), (2, 9, 898, 84, 175), (2, 9, 896, 83, 176), (2, 10, 68719216632, 82, 177), (2, 10, 68451043312, 81, 178), (2, 10, 1930, 80, 179), (2, 10, 34359740288, 79, 180), (2, 10, 1922, 78, 181), (2, 10, 1920, 77, 182), (2, 11, 68719218680, 76, 183), (2, 11, 68451045360, 75, 184), (2, 11, 3978, 74, 185), (2, 11, 34359742336, 73, 186), (2, 11, 3970, 72, 187), (2, 11, 3968, 71, 188), (2, 12, 68719222776, 70, 189), (2, 12, 68451049456, 69, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 8074, 68, 191), (2, 12, 34359746432, 67, 192), (2, 12, 8066, 66, 193), (2, 12, 8064, 65, 194), (2, 13, 68719230968, 64, 195), (2, 13, 68451057648, 63, 196), (2, 13, 16266, 62, 197), (2, 13, 34359754624, 61, 198), (2, 13, 16258, 60, 199), (2, 13, 16256, 59, 200), (2, 14, 68719247352, 58, 201), (2, 14, 68451074032, 57, 202), (2, 14, 32650, 56, 203), (2, 14, 34359771008, 55, 204), (2, 14, 32642, 54, 205), (2, 14, 32640, 53, 206), (2, 15, 68719280120, 52, 207), (2, 15, 68451106800, 51, 208), (2, 15, 65418, 50, 209), (2, 15, 34359803776, 49, 210), (2, 15, 65410, 48, 211), (2, 15, 65408, 47, 212), (2, 17, 68451303266, 46, 213), (2, 17, 261888, 45, 214), (2, 16, 68719345656, 44, 215), (2, 16, 68451172336, 43, 216), (2, 16, 130954, 42, 217), (2, 16, 34359869312, 41, 218), (2, 16, 130946, 40, 219), (2, 16, 130944, 39, 220), (2, 18, 68451565410, 38, 221), (2, 18, 524032, 37, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 19, 68452089698, 36, 223), (2, 19, 1048320, 35, 224), (2, 20, 68453138274, 34, 225), (2, 20, 2096896, 33, 226), (2, 21, 68455235426, 32, 227), (2, 21, 4194048, 31, 228), (2, 22, 68459429730, 30, 229), (2, 22, 8388352, 29, 230), (2, 23, 68467818338, 28, 231), (2, 23, 16776960, 27, 232), (2, 24, 68484595554, 26, 233), (2, 24, 33554176, 25, 234), (2, 25, 68518149986, 24, 235), (2, 25, 67108608, 23, 236), (2, 26, 68585258850, 22, 237), (2, 26, 134217472, 21, 238), (2, 27, 68719476578, 20, 239), (2, 27, 268435200, 19, 240), (2, 1, 268434555, 18, 241), (2, 28, 536870524, 17, 242), (2, 29, 1073741436, 16, 243), (2, 30, 2147483260, 15, 244), (2, 0, 385, 14, 245), (2, 0, 67914170113, 13, 246), (2, 31, 4294966908, 12, 247), (2, 3, 393, 11, 248), (2, 3, 67914170121, 10, 249), (2, 32, 8589934204, 9, 250), (2, 4, 409, 8, 251), (2, 4, 67914170137, 7, 252), (2, 33, 17179868796, 6, 253), (2, 5, 441, 5, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 5, 67914170169, 4, 255), (2, 34, 34359737980, 3, 256), (2, 6, 505, 2, 257), (2, 6, 67914170233, 1, 258), (2, 35, 68719476348, 0, 259)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 36) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 36) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 36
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
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 36) (hI : Inv m d)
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
    (List.range 36).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 36).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 36).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 36) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 36, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 36, (∀ w ∈ m x, w < 36 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 132 260 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 36, (∀ w ∈ m v, w < 36 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 36, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 132 260 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31062

theorem PEqualNP.Outside.L_lib_31062 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 28], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]
∀ M : List (List ℕ), M.length = 36 →
  (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31062.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
