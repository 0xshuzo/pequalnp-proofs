import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31196

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 25], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 2], [0, 1]]

def dom0 : List Nat := [67108852, 67108729, 33554426, 67108837, 67108811, 67108765, 67108793, 67108475, 67108094, 67107323, 67105790, 67102715, 67096574, 67084283, 67059710, 67010555, 66912254, 66715643, 66322430, 65535995, 63963134, 60817403, 54525950, 41943035, 50331642, 33554428]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 26, ∃ w < 26, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 26) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 26).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 5 && b.testBit 10 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 26) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 26 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 26 ∧ s.testBit y = true}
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 5 < 26) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 10 < 26) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33554470, 33554329, 0, 0), (0, 419, 67108444, 0, 0), (0, 33554548, 33554315, 0, 0), (0, 419, 33554012, 0, 0), (0, 934, 67107865, 0, 0), (0, 116, 67108747, 0, 0), (0, 934, 67107849, 0, 0), (0, 33554470, 33554313, 0, 0), (0, 934, 67107841, 0, 0), (0, 33554470, 33554305, 0, 0), (0, 423, 33553920, 0, 0), (0, 39, 67108736, 0, 0), (0, 117, 67108746, 0, 0), (0, 423, 16776704, 0, 0), (0, 39, 50331520, 0, 0), (0, 117, 50331530, 0, 0), (0, 423, 8388096, 0, 0), (0, 39, 41942912, 0, 0), (0, 117, 41942922, 0, 0), (0, 423, 4193792, 0, 0), (0, 39, 37748608, 0, 0), (0, 117, 37748618, 0, 0), (0, 423, 2096640, 0, 0), (0, 39, 35651456, 0, 0), (0, 117, 35651466, 0, 0), (0, 423, 1048064, 0, 0), (0, 39, 34602880, 0, 0), (0, 117, 34602890, 0, 0), (0, 423, 523776, 0, 0), (0, 39, 34078592, 0, 0), (0, 117, 34078602, 0, 0), (0, 423, 261632, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 39, 33816448, 0, 0), (0, 117, 33816458, 0, 0), (0, 423, 130560, 0, 0), (0, 39, 33685376, 0, 0), (0, 117, 33685386, 0, 0), (0, 423, 65024, 0, 0), (0, 39, 33619840, 0, 0), (0, 117, 33619850, 0, 0), (0, 423, 32256, 0, 0), (0, 39, 33587072, 0, 0), (0, 117, 33587082, 0, 0), (0, 930, 67107933, 0, 0), (0, 994, 67107869, 0, 0), (0, 33555362, 33553501, 0, 0), (0, 423, 15872, 0, 0), (0, 39, 33570688, 0, 0), (0, 117, 33570698, 0, 0), (0, 418, 67108445, 0, 0), (0, 482, 67108381, 0, 0), (0, 33554850, 33554013, 0, 0), (0, 423, 7680, 0, 0), (0, 39, 33562496, 0, 0), (0, 117, 33562506, 0, 0), (0, 162, 67108701, 0, 0), (0, 226, 67108637, 0, 0), (0, 33554594, 33554269, 0, 0), (0, 423, 3584, 0, 0), (0, 39, 33558400, 0, 0), (0, 117, 33558410, 0, 0), (0, 34, 67108829, 0, 0), (0, 35, 67108828, 0, 0), (0, 43, 67108820, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 59, 67108804, 0, 0), (0, 98, 67108765, 0, 0), (0, 244, 67108619, 0, 0), (0, 33554466, 33554397, 0, 0), (0, 33554676, 33554187, 0, 0), (0, 4131, 67104732, 0, 0), (0, 28707, 67080156, 0, 0), (0, 114723, 66994140, 0, 0), (0, 458787, 66650076, 0, 0), (0, 1835043, 65273820, 0, 0), (0, 7340067, 59768796, 0, 0), (0, 12583035, 54525828, 0, 0), (0, 16777339, 50331524, 0, 0), (0, 33555300, 33553419, 0, 0), (0, 163, 67108700, 0, 0), (0, 171, 67108692, 0, 0), (0, 187, 67108676, 0, 0), (0, 4259, 67104604, 0, 0), (0, 28835, 67080028, 0, 0), (0, 114851, 66994012, 0, 0), (0, 458915, 66649948, 0, 0), (0, 1835171, 65273692, 0, 0), (0, 7340195, 59768668, 0, 0), (0, 12583163, 54525700, 0, 0), (0, 16777467, 50331396, 0, 0), (0, 33555300, 33553547, 0, 0), (0, 33554804, 33554059, 0, 0), (0, 33554812, 33554051, 0, 0), (0, 33556852, 33552011, 0, 0), (0, 33562996, 33545867, 0, 0), (0, 33587572, 33521291, 0, 0), (0, 33685876, 33422987, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 34079092, 33029771, 0, 0), (0, 35651956, 31456907, 0, 0), (0, 41943412, 25165451, 0, 0), (0, 58720628, 8388235, 0, 0), (0, 33569140, 33539723, 0, 0), (0, 33612148, 33496715, 0, 0), (0, 33784180, 33324683, 0, 0), (0, 34472308, 32636555, 0, 0), (0, 37224820, 29884043, 0, 0), (0, 65012084, 2096779, 0, 0), (0, 675, 67108188, 0, 0), (0, 33553274, 33555589, 0, 0), (0, 683, 67108180, 0, 0), (0, 33553266, 33555597, 0, 0), (0, 699, 67108164, 0, 0), (0, 33553186, 33555677, 0, 0), (0, 33553250, 33555613, 0, 0), (0, 33553202, 33555661, 0, 0), (0, 109, 67108754, 0, 0), (0, 33553202, 33555653, 0, 0), (0, 4771, 67104092, 0, 0), (0, 29347, 67079516, 0, 0), (0, 115363, 66993500, 0, 0), (0, 459427, 66649436, 0, 0), (0, 1835683, 65273180, 0, 0), (0, 7340707, 59768156, 0, 0), (0, 12583675, 54525188, 0, 0), (0, 16777915, 50330948, 0, 0), (0, 16775970, 50332893, 0, 0), (0, 16776034, 50332829, 0, 0), (0, 8387362, 58721501, 0, 0), (0, 8387426, 58721437, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4193058, 62915805, 0, 0), (0, 4193122, 62915741, 0, 0), (0, 2095906, 65012957, 0, 0), (0, 2095970, 65012893, 0, 0), (0, 1047330, 66061533, 0, 0), (0, 1047394, 66061469, 0, 0), (0, 523042, 66585821, 0, 0), (0, 523106, 66585757, 0, 0), (0, 260898, 66847965, 0, 0), (0, 260962, 66847901, 0, 0), (0, 129826, 66979037, 0, 0), (0, 129890, 66978973, 0, 0), (0, 64290, 67044573, 0, 0), (0, 64354, 67044509, 0, 0), (0, 31522, 67077341, 0, 0), (0, 31586, 67077277, 0, 0), (0, 15138, 67093725, 0, 0), (0, 15202, 67093661, 0, 0), (0, 6946, 67101917, 0, 0), (0, 7010, 67101853, 0, 0), (0, 2850, 67106013, 0, 0), (0, 2914, 67105949, 0, 0), (0, 295, 1664, 0, 0), (0, 39, 33556352, 0, 0), (0, 6819, 67102044, 0, 0), (0, 117, 33556362, 0, 0), (0, 40, 67108823, 0, 0), (0, 48, 67108815, 0, 0), (0, 49, 67108814, 0, 0), (0, 45, 67108818, 0, 0), (0, 33553072, 33555791, 0, 0), (0, 305, 67108558, 0, 0)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33554733, 33554130, 0, 0), (0, 96, 67108767, 0, 0), (0, 38, 67108825, 0, 0), (0, 2854, 67105881, 0, 0), (0, 39, 67108824, 0, 0), (2, 6, 67105881, 163, 164), (2, 2, 38, 162, 165), (2, 6, 96, 161, 166), (2, 5, 33554733, 160, 167), (2, 5, 305, 159, 168), (2, 5, 33553072, 158, 169), (2, 5, 45, 157, 170), (2, 5, 49, 156, 171), (2, 5, 48, 155, 172), (2, 5, 40, 154, 173), (2, 10, 33556362, 153, 174), (2, 10, 67102044, 152, 175), (2, 10, 33556352, 151, 176), (2, 10, 1664, 150, 177), (2, 11, 2914, 149, 178), (2, 11, 2850, 148, 179), (2, 12, 7010, 147, 180), (2, 12, 6946, 146, 181), (2, 13, 15202, 145, 182), (2, 13, 15138, 144, 183), (2, 14, 31586, 143, 184), (2, 14, 31522, 142, 185), (2, 15, 64354, 141, 186), (2, 15, 64290, 140, 187), (2, 16, 129890, 139, 188), (2, 16, 129826, 138, 189), (2, 17, 260962, 137, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 17, 260898, 136, 191), (2, 18, 523106, 135, 192), (2, 18, 523042, 134, 193), (2, 19, 1047394, 133, 194), (2, 19, 1047330, 132, 195), (2, 20, 2095970, 131, 196), (2, 20, 2095906, 130, 197), (2, 21, 4193122, 129, 198), (2, 21, 4193058, 128, 199), (2, 22, 8387426, 127, 200), (2, 22, 8387362, 126, 201), (2, 23, 16776034, 125, 202), (2, 23, 16775970, 124, 203), (2, 9, 16777915, 123, 204), (2, 9, 12583675, 122, 205), (2, 9, 7340707, 121, 206), (2, 9, 1835683, 120, 207), (2, 9, 459427, 119, 208), (2, 9, 115363, 118, 209), (2, 9, 29347, 117, 210), (2, 9, 4771, 116, 211), (2, 0, 33555653, 115, 212), (2, 4, 67108754, 114, 213), (2, 3, 33555661, 113, 214), (2, 24, 33553250, 112, 215), (2, 24, 33553186, 111, 216), (2, 9, 699, 110, 217), (2, 3, 33555597, 109, 218), (2, 9, 683, 108, 219), (2, 0, 33555589, 107, 220), (2, 9, 675, 106, 221), (2, 8, 65012084, 105, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 8, 37224820, 104, 223), (2, 8, 34472308, 103, 224), (2, 8, 33784180, 102, 225), (2, 8, 33612148, 101, 226), (2, 8, 33569140, 100, 227), (2, 8, 58720628, 99, 228), (2, 8, 41943412, 98, 229), (2, 8, 35651956, 97, 230), (2, 8, 34079092, 96, 231), (2, 8, 33685876, 95, 232), (2, 8, 33587572, 94, 233), (2, 8, 33562996, 93, 234), (2, 8, 33556852, 92, 235), (2, 8, 33554812, 91, 236), (2, 8, 33554804, 90, 237), (2, 7, 33553547, 89, 238), (2, 7, 16777467, 88, 239), (2, 7, 12583163, 87, 240), (2, 7, 7340195, 86, 241), (2, 7, 1835171, 85, 242), (2, 7, 458915, 84, 243), (2, 7, 114851, 83, 244), (2, 7, 28835, 82, 245), (2, 7, 4259, 81, 246), (2, 7, 187, 80, 247), (2, 7, 171, 79, 248), (2, 7, 163, 78, 249), (2, 1, 33553419, 77, 250), (2, 1, 16777339, 76, 251), (2, 1, 12583035, 75, 252), (2, 1, 7340067, 74, 253), (2, 1, 1835043, 73, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 458787, 72, 255), (2, 1, 114723, 71, 256), (2, 1, 28707, 70, 257), (2, 1, 4131, 69, 258), (2, 25, 33554676, 68, 259), (2, 1, 33554466, 67, 260), (2, 2, 244, 66, 261), (2, 1, 98, 65, 262), (2, 1, 59, 64, 263), (2, 1, 43, 63, 264), (2, 1, 35, 62, 265), (2, 1, 34, 61, 266), (2, 11, 33558410, 60, 267), (2, 11, 33558400, 59, 268), (2, 11, 3584, 58, 269), (2, 7, 33554594, 57, 270), (2, 7, 226, 56, 271), (2, 7, 162, 55, 272), (2, 12, 33562506, 54, 273), (2, 12, 33562496, 53, 274), (2, 12, 7680, 52, 275), (2, 8, 33554850, 51, 276), (2, 8, 482, 50, 277), (2, 8, 418, 49, 278), (2, 13, 33570698, 48, 279), (2, 13, 33570688, 47, 280), (2, 13, 15872, 46, 281), (2, 9, 33555362, 45, 282), (2, 9, 994, 44, 283), (2, 9, 930, 43, 284), (2, 14, 33587082, 42, 285), (2, 14, 33587072, 41, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 32256, 40, 287), (2, 15, 33619850, 39, 288), (2, 15, 33619840, 38, 289), (2, 15, 65024, 37, 290), (2, 16, 33685386, 36, 291), (2, 16, 33685376, 35, 292), (2, 16, 130560, 34, 293), (2, 17, 33816458, 33, 294), (2, 17, 33816448, 32, 295), (2, 17, 261632, 31, 296), (2, 18, 34078602, 30, 297), (2, 18, 34078592, 29, 298), (2, 18, 523776, 28, 299), (2, 19, 34602890, 27, 300), (2, 19, 34602880, 26, 301), (2, 19, 1048064, 25, 302), (2, 20, 35651466, 24, 303), (2, 20, 35651456, 23, 304), (2, 20, 2096640, 22, 305), (2, 21, 37748618, 21, 306), (2, 21, 37748608, 20, 307), (2, 21, 4193792, 19, 308), (2, 22, 41942922, 18, 309), (2, 22, 41942912, 17, 310), (2, 22, 8388096, 16, 311), (2, 23, 50331530, 15, 312), (2, 23, 50331520, 14, 313), (2, 23, 16776704, 13, 314), (2, 24, 67108746, 12, 315), (2, 24, 67108736, 11, 316), (2, 24, 33553920, 10, 317), (2, 0, 33554305, 9, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 67107841, 8, 319), (2, 3, 33554313, 7, 320), (2, 3, 67107849, 6, 321), (2, 2, 116, 5, 322), (2, 4, 67107865, 4, 323), (2, 2, 33554012, 3, 324), (2, 25, 33554548, 2, 325), (2, 25, 67108444, 1, 326), (2, 4, 33554329, 0, 327)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 26) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 26) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 26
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
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 26) (hI : Inv m d)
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
    (List.range 26).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 26).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 26).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 26) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 26, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 26, (∀ w ∈ m x, w < 26 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 166 328 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 26, (∀ w ∈ m v, w < 26 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 26, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 166 328 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31196

theorem PEqualNP.Outside.L_lib_31196 : let N : List (List ℕ) := [[1, 3], [2, 7], [0, 25], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 26 →
  (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31196.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
