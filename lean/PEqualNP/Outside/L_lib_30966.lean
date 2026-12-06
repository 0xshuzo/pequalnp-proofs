import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30966

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 13], [4, 15], [5, 18], [6, 19], [0, 20], [1, 8], [2, 9], [1, 2], [2, 11], [3, 12], [2, 3], [3, 14], [3, 4], [4, 16], [5, 17], [4, 5], [5, 6], [0, 6], [0, 21, 23], [1, 22], [0, 1], [1, 22]]

def dom0 : List Nat := [16777084, 16776185, 16769011, 16744423, 16515023, 16252831, 15728574, 16776829, 16776443, 16776697, 16774139, 16771063, 16773107, 16752631, 16760807, 16678895, 16580575, 16646095, 16514975, 16252862, 10485761, 10485757, 12582908, 4194301]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 23 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 24, ∃ w < 24, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 24) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 24).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 4 && b.testBit 23 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 24) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 24 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 24 ∧ s.testBit y = true}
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 4 < 24) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 23 < 24) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 287189, 16490026, 0, 0), (0, 25077, 15965706, 0, 0), (0, 549301, 16227914, 0, 0), (0, 811444, 15965771, 0, 0), (0, 3148922, 13366149, 0, 0), (0, 3411034, 13366181, 0, 0), (0, 753720, 16023495, 0, 0), (0, 25077, 15834634, 0, 0), (0, 549301, 16096842, 0, 0), (0, 811444, 15834699, 0, 0), (0, 25077, 15769098, 0, 0), (0, 549301, 16031306, 0, 0), (0, 811444, 15769163, 0, 0), (0, 25077, 15736330, 0, 0), (0, 549301, 15998538, 0, 0), (0, 811444, 15736395, 0, 0), (0, 3148922, 13120389, 0, 0), (0, 3411034, 13349797, 0, 0), (0, 3148922, 13112197, 0, 0), (0, 3411034, 13341605, 0, 0), (0, 509, 15736322, 0, 0), (0, 3415154, 13362061, 0, 0), (0, 524733, 16023106, 0, 0), (0, 811444, 15736387, 0, 0), (0, 3447890, 13329325, 0, 0), (0, 3546194, 13231021, 0, 0), (0, 509, 15732226, 0, 0), (0, 3411058, 13366157, 0, 0), (0, 524733, 16019010, 0, 0), (0, 811444, 15732291, 0, 0), (0, 3443794, 13333421, 0, 0), (0, 3542098, 13235117, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3145854, 13108097, 0, 0), (0, 7864313, 8388614, 0, 0), (0, 754617, 16022598, 0, 0), (0, 8224753, 8421390, 0, 0), (0, 8224753, 8388622, 0, 0), (0, 3427422, 13341601, 0, 0), (0, 3431510, 13345705, 0, 0), (0, 3407966, 13344673, 0, 0), (0, 7619569, 8633358, 0, 0), (0, 7619537, 9157678, 0, 0), (0, 3423350, 13353865, 0, 0), (0, 7603185, 8649742, 0, 0), (0, 785470, 15991745, 0, 0), (0, 7603185, 8420358, 0, 0), (0, 7603185, 8518670, 0, 0), (0, 7603185, 8403974, 0, 0), (0, 7603185, 8395782, 0, 0), (0, 7610869, 8445450, 0, 0), (0, 7619061, 8437258, 0, 0), (0, 7610869, 8412682, 0, 0), (0, 7619061, 8404490, 0, 0), (0, 3424374, 13352329, 0, 0), (0, 3416182, 13360521, 0, 0), (0, 754105, 16023110, 0, 0), (0, 509, 15730178, 0, 0), (0, 3409010, 13368205, 0, 0), (0, 3425394, 13351821, 0, 0), (0, 3417202, 13360013, 0, 0), (0, 786876, 15730243, 0, 0), (0, 3441746, 13335469, 0, 0), (0, 3540050, 13237165, 0, 0), (0, 509, 15729154, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 3407986, 13369229, 0, 0), (0, 3424370, 13352845, 0, 0), (0, 3416178, 13361037, 0, 0), (0, 786876, 15729219, 0, 0), (0, 3440722, 13336493, 0, 0), (0, 3539026, 13238189, 0, 0), (0, 3407984, 13369231, 0, 0), (0, 3432572, 13344643, 0, 0), (0, 3465340, 13311875, 0, 0), (0, 3408496, 13368719, 0, 0), (0, 3425396, 13351819, 0, 0), (0, 3428468, 13348747, 0, 0), (0, 3539024, 13238191, 0, 0), (0, 3408848, 13368367, 0, 0), (0, 3424374, 13107329, 0, 0), (0, 753849, 16023366, 0, 0), (0, 756921, 16020294, 0, 0), (0, 759993, 16017222, 0, 0), (0, 3424342, 13352105, 0, 0), (0, 3416150, 13360297, 0, 0), (0, 3424374, 13107201, 0, 0), (0, 7864189, 8388738, 0, 0), (0, 786876, 15728705, 0, 0), (0, 753721, 16023494, 0, 0), (0, 756793, 16020422, 0, 0), (0, 291701, 15961226, 0, 0), (0, 756922, 16020293, 0, 0), (0, 786748, 15728833, 0, 0), (0, 786748, 15736515, 0, 0), (0, 291701, 15830154, 0, 0), (0, 291701, 15731842, 0, 0), (0, 291701, 15764618, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 291701, 15731850, 0, 0), (0, 291701, 15729794, 0, 0), (0, 759865, 16017350, 0, 0), (0, 3424342, 13351977, 0, 0), (0, 3416150, 13360169, 0, 0), (0, 262256, 16514959, 0, 0), (0, 286844, 16490371, 0, 0), (0, 319612, 16457603, 0, 0), (0, 287860, 16489355, 0, 0), (0, 290932, 16486283, 0, 0), (0, 393296, 16383919, 0, 0), (0, 287700, 16489515, 0, 0), (0, 127, 15728640, 0, 0), (0, 7602288, 9174927, 0, 0), (0, 7626876, 9150339, 0, 0), (0, 7659644, 9117571, 0, 0), (0, 7602800, 9174415, 0, 0), (0, 7619700, 9157515, 0, 0), (0, 7622772, 9154443, 0, 0), (0, 524351, 16016320, 0, 0), (0, 7733328, 9043887, 0, 0), (0, 7932024, 8390531, 0, 0), (0, 7932024, 8389507, 0, 0), (0, 24, 16777191, 0, 0), (0, 16400, 16760815, 0, 0), (0, 32784, 16744431, 0, 0), (0, 131088, 16646127, 0, 0), (0, 31, 16777184, 0, 0), (0, 159, 16777056, 0, 0), (0, 24852, 16752363, 0, 0), (0, 25495, 16751720, 0, 0), (0, 1054, 16776161, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2072, 16775143, 0, 0), (0, 4120, 16773095, 0, 0), (0, 229400, 16547815, 0, 0), (0, 549269, 16227946, 0, 0), (0, 1073557, 15703658, 0, 0), (0, 2122647, 14654568, 0, 0), (0, 4219285, 12557930, 0, 0), (0, 48, 16777167, 0, 0), (0, 56, 16777159, 0, 0), (0, 16432, 16760783, 0, 0), (0, 32824, 16744391, 0, 0), (0, 98360, 16678855, 0, 0), (0, 229432, 16547783, 0, 0), (0, 262192, 16515023, 0, 0), (0, 786512, 15990703, 0, 0), (0, 63, 16777152, 0, 0), (0, 786513, 15990702, 0, 0), (0, 191, 16777024, 0, 0), (0, 786641, 15990574, 0, 0), (0, 549557, 16227658, 0, 0), (0, 3415410, 13361805, 0, 0), (0, 549557, 16096586, 0, 0), (0, 3411314, 13365901, 0, 0), (0, 3742834, 12641165, 0, 0), (0, 3742834, 12608397, 0, 0), (0, 316, 16776899, 0, 0), (0, 786901, 15990314, 0, 0), (0, 803285, 15973930, 0, 0), (0, 857914, 15728837, 0, 0), (0, 7602929, 9174286, 0, 0), (0, 786480, 15736775, 0, 0), (2, 19, 9174286, 157, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 7, 15728837, 156, 159), (2, 2, 803285, 155, 160), (2, 2, 786901, 154, 161), (2, 5, 316, 153, 162), (2, 3, 12608397, 152, 163), (2, 15, 12641165, 151, 164), (2, 11, 3411314, 150, 165), (2, 16, 16096586, 149, 166), (2, 12, 3415410, 148, 167), (2, 17, 16227658, 147, 168), (2, 7, 786641, 146, 169), (2, 5, 191, 145, 170), (2, 0, 786513, 144, 171), (2, 5, 63, 143, 172), (2, 6, 786512, 142, 173), (2, 5, 262192, 141, 174), (2, 5, 229432, 140, 175), (2, 5, 98360, 139, 176), (2, 5, 32824, 138, 177), (2, 5, 16432, 137, 178), (2, 5, 56, 136, 179), (2, 5, 48, 135, 180), (2, 4, 4219285, 134, 181), (2, 4, 2122647, 133, 182), (2, 4, 1073557, 132, 183), (2, 4, 549269, 131, 184), (2, 4, 229400, 130, 185), (2, 4, 4120, 129, 186), (2, 4, 2072, 128, 187), (2, 4, 1054, 127, 188), (2, 4, 25495, 126, 189), (2, 4, 24852, 125, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 159, 124, 191), (2, 4, 31, 123, 192), (2, 4, 131088, 122, 193), (2, 4, 32784, 121, 194), (2, 4, 16400, 120, 195), (2, 4, 24, 119, 196), (2, 1, 8389507, 118, 197), (2, 10, 8390531, 117, 198), (2, 22, 7733328, 116, 199), (2, 22, 16016320, 115, 200), (2, 22, 7622772, 114, 201), (2, 22, 7619700, 113, 202), (2, 22, 7602800, 112, 203), (2, 22, 7659644, 111, 204), (2, 22, 7626876, 110, 205), (2, 22, 7602288, 109, 206), (2, 22, 15728640, 108, 207), (2, 6, 287700, 107, 208), (2, 6, 393296, 106, 209), (2, 6, 290932, 105, 210), (2, 6, 287860, 104, 211), (2, 6, 319612, 103, 212), (2, 6, 286844, 102, 213), (2, 6, 262256, 101, 214), (2, 0, 13360169, 100, 215), (2, 0, 13351977, 99, 216), (2, 0, 759865, 98, 217), (2, 10, 15729794, 97, 218), (2, 3, 15731850, 96, 219), (2, 15, 15764618, 95, 220), (2, 11, 15731842, 94, 221), (2, 16, 15830154, 93, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 15736515, 92, 223), (2, 7, 15728833, 91, 224), (2, 19, 756922, 90, 225), (2, 17, 15961226, 89, 226), (2, 0, 756793, 88, 227), (2, 0, 753721, 87, 228), (2, 0, 15728705, 86, 229), (2, 1, 8388738, 85, 230), (2, 0, 13107201, 84, 231), (2, 7, 13360297, 83, 232), (2, 7, 13352105, 82, 233), (2, 7, 759993, 81, 234), (2, 7, 756921, 80, 235), (2, 7, 753849, 79, 236), (2, 7, 13107329, 78, 237), (2, 21, 3408848, 77, 238), (2, 21, 3539024, 76, 239), (2, 21, 3428468, 75, 240), (2, 21, 3425396, 74, 241), (2, 21, 3408496, 73, 242), (2, 21, 3465340, 72, 243), (2, 21, 3432572, 71, 244), (2, 21, 3407984, 70, 245), (2, 1, 3539026, 69, 246), (2, 1, 3440722, 68, 247), (2, 1, 15729219, 67, 248), (2, 1, 3416178, 66, 249), (2, 1, 3424370, 65, 250), (2, 1, 3407986, 64, 251), (2, 1, 15729154, 63, 252), (2, 10, 3540050, 62, 253), (2, 10, 3441746, 61, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 10, 15730243, 60, 255), (2, 10, 3417202, 59, 256), (2, 10, 3425394, 58, 257), (2, 10, 3409010, 57, 258), (2, 10, 15730178, 56, 259), (2, 8, 754105, 55, 260), (2, 8, 13360521, 54, 261), (2, 8, 13352329, 53, 262), (2, 3, 8404490, 52, 263), (2, 3, 8412682, 51, 264), (2, 15, 8437258, 50, 265), (2, 15, 8445450, 49, 266), (2, 2, 8395782, 48, 267), (2, 13, 8403974, 47, 268), (2, 16, 8518670, 46, 269), (2, 14, 8420358, 45, 270), (2, 19, 785470, 44, 271), (2, 17, 8649742, 43, 272), (2, 9, 13353865, 42, 273), (2, 19, 9157678, 41, 274), (2, 17, 8633358, 40, 275), (2, 9, 13344673, 39, 276), (2, 9, 13345705, 38, 277), (2, 9, 13341601, 37, 278), (2, 3, 8388622, 36, 279), (2, 15, 8421390, 35, 280), (2, 9, 754617, 34, 281), (2, 2, 8388614, 33, 282), (2, 9, 13108097, 32, 283), (2, 11, 3542098, 31, 284), (2, 11, 3443794, 30, 285), (2, 11, 15732291, 29, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 11, 16019010, 28, 287), (2, 11, 3411058, 27, 288), (2, 11, 15732226, 26, 289), (2, 12, 3546194, 25, 290), (2, 12, 3447890, 24, 291), (2, 12, 15736387, 23, 292), (2, 12, 16023106, 22, 293), (2, 12, 3415154, 21, 294), (2, 12, 15736322, 20, 295), (2, 2, 13341605, 19, 296), (2, 2, 13112197, 18, 297), (2, 13, 13349797, 17, 298), (2, 13, 13120389, 16, 299), (2, 3, 15736395, 15, 300), (2, 3, 15998538, 14, 301), (2, 3, 15736330, 13, 302), (2, 15, 15769163, 12, 303), (2, 15, 16031306, 11, 304), (2, 15, 15769098, 10, 305), (2, 16, 15834699, 9, 306), (2, 16, 16096842, 8, 307), (2, 16, 15834634, 7, 308), (2, 19, 753720, 6, 309), (2, 14, 13366181, 5, 310), (2, 14, 13366149, 4, 311), (2, 17, 15965771, 3, 312), (2, 17, 16227914, 2, 313), (2, 17, 15965706, 1, 314), (2, 19, 16490026, 0, 315)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 24) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 24) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 24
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
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 24) (hI : Inv m d)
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
    (List.range 24).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 24).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 24).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 24) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 24, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 24, (∀ w ∈ m x, w < 24 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 160 316 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 24, (∀ w ∈ m v, w < 24 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 24, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 160 316 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30966

theorem PEqualNP.Outside.L_lib_30966 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 13], [4, 15], [5, 18], [6, 19], [0, 20], [1, 8], [2, 9], [1, 2], [2, 11], [3, 12], [2, 3], [3, 14], [3, 4], [4, 16], [5, 17], [4, 5], [5, 6], [0, 6], [0, 21, 23], [1, 22], [0, 1], [1, 22]]
∀ M : List (List ℕ), M.length = 24 →
  (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 23 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30966.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
