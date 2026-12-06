import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30992

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 6], [0, 7], [1, 4], [2, 5], [1, 2], [0, 2], [0, 8], [1, 9], [0, 10], [1, 11], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1]]

def dom0 : List Nat := [8388596, 8388537, 8388474, 8388581, 8388555, 8388569, 8388538, 8388222, 8387837, 8387070, 8385533, 8382462, 8376317, 8364030, 8339453, 8290302, 8191997, 7995390, 7602173, 6815742, 5242877, 2097150, 4194300]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 17 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 23, ∃ w < 23, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 23) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 23).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 6 && b.testBit 17 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 23) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 23 ∧ s.testBit y = true}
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 6 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 17 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 67, 8388540, 0, 0), (0, 67, 4194236, 0, 0), (0, 93, 8388514, 0, 0), (0, 67, 2097084, 0, 0), (0, 67, 1048508, 0, 0), (0, 67, 524220, 0, 0), (0, 67, 262076, 0, 0), (0, 131012, 8257595, 0, 0), (0, 4325316, 4063291, 0, 0), (0, 8257476, 131131, 0, 0), (0, 65476, 8323131, 0, 0), (0, 4259780, 4128827, 0, 0), (0, 8191940, 196667, 0, 0), (0, 32708, 8355899, 0, 0), (0, 4227012, 4161595, 0, 0), (0, 8159172, 229435, 0, 0), (0, 16324, 8372283, 0, 0), (0, 4210628, 4177979, 0, 0), (0, 8142788, 245819, 0, 0), (0, 8132, 8380475, 0, 0), (0, 4202436, 4186171, 0, 0), (0, 8134596, 254011, 0, 0), (0, 4036, 8384571, 0, 0), (0, 4198340, 4190267, 0, 0), (0, 8130500, 258107, 0, 0), (0, 1988, 8386619, 0, 0), (0, 4196292, 4192315, 0, 0), (0, 8128452, 260155, 0, 0), (0, 121, 8388486, 0, 0), (0, 633, 8387974, 0, 0), (0, 2169, 8386438, 0, 0), (0, 8313, 8380294, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 32889, 8355718, 0, 0), (0, 98425, 8290182, 0, 0), (0, 524409, 7864198, 0, 0), (0, 2097273, 6291334, 0, 0), (0, 6291577, 2097030, 0, 0), (0, 3705, 8384902, 0, 0), (0, 14457, 8374150, 0, 0), (0, 57465, 8331142, 0, 0), (0, 7864441, 524166, 0, 0), (0, 454, 8388153, 0, 0), (0, 964, 8387643, 0, 0), (0, 4195268, 4193339, 0, 0), (0, 8127428, 261179, 0, 0), (0, 89, 8388518, 0, 0), (0, 601, 8388006, 0, 0), (0, 2137, 8386470, 0, 0), (0, 8281, 8380326, 0, 0), (0, 32857, 8355750, 0, 0), (0, 524377, 7864230, 0, 0), (0, 2097241, 6291366, 0, 0), (0, 6291545, 2097062, 0, 0), (0, 3673, 8384934, 0, 0), (0, 14425, 8374182, 0, 0), (0, 57433, 8331174, 0, 0), (0, 7864409, 524198, 0, 0), (0, 454, 8388121, 0, 0), (0, 452, 8388155, 0, 0), (0, 4194756, 4193851, 0, 0), (0, 8126916, 261691, 0, 0), (0, 73, 8388534, 0, 0), (0, 585, 8388022, 0, 0), (0, 2121, 8386486, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8265, 8380342, 0, 0), (0, 32841, 8355766, 0, 0), (0, 524361, 7864246, 0, 0), (0, 2097225, 6291382, 0, 0), (0, 6291529, 2097078, 0, 0), (0, 3657, 8384950, 0, 0), (0, 14409, 8374198, 0, 0), (0, 57417, 8331190, 0, 0), (0, 7864393, 524214, 0, 0), (0, 454, 8388105, 0, 0), (0, 196, 8388411, 0, 0), (0, 4194500, 4194107, 0, 0), (0, 8126660, 261947, 0, 0), (0, 65, 8388542, 0, 0), (0, 577, 8388030, 0, 0), (0, 2113, 8386494, 0, 0), (0, 8257, 8380350, 0, 0), (0, 32833, 8355774, 0, 0), (0, 524353, 7864254, 0, 0), (0, 2097217, 6291390, 0, 0), (0, 6291521, 2097086, 0, 0), (0, 3649, 8384958, 0, 0), (0, 14401, 8374206, 0, 0), (0, 57409, 8331198, 0, 0), (0, 7864385, 524222, 0, 0), (0, 454, 8388097, 0, 0), (0, 1013, 8387594, 0, 0), (0, 68, 8388539, 0, 0), (0, 193, 8388414, 0, 0), (0, 1017, 8387590, 0, 0), (0, 100, 8388507, 0, 0), (0, 66, 8388541, 0, 0)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4194368, 4194239, 0, 0), (0, 74, 8388533, 0, 0), (0, 482, 8388125, 0, 0), (0, 1858, 8386749, 0, 0), (0, 7234, 8381373, 0, 0), (0, 28738, 8359869, 0, 0), (0, 114754, 8273853, 0, 0), (0, 262210, 8126397, 0, 0), (0, 8126530, 262077, 0, 0), (0, 84, 8388523, 0, 0), (0, 131068, 8257539, 0, 0), (0, 65532, 8323075, 0, 0), (0, 92, 8388515, 0, 0), (0, 249, 8388358, 0, 0), (0, 217, 8388390, 0, 0), (0, 201, 8388406, 0, 0), (0, 889, 8387718, 0, 0), (0, 212, 8388395, 0, 0), (0, 228, 8388379, 0, 0), (0, 220, 8388387, 0, 0), (0, 32596, 8356011, 0, 0), (0, 32628, 8355979, 0, 0), (0, 32636, 8355971, 0, 0), (0, 16212, 8372395, 0, 0), (0, 16244, 8372363, 0, 0), (0, 16252, 8372355, 0, 0), (0, 8020, 8380587, 0, 0), (0, 8052, 8380555, 0, 0), (0, 8060, 8380547, 0, 0), (0, 377, 8388230, 0, 0), (0, 2425, 8386182, 0, 0), (0, 8569, 8380038, 0, 0)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 33145, 8355462, 0, 0), (0, 65913, 8322694, 0, 0), (0, 14713, 8373894, 0, 0), (0, 57721, 8330886, 0, 0), (0, 1734, 8386873, 0, 0), (0, 3449, 8385158, 0, 0), (0, 852, 8387755, 0, 0), (0, 884, 8387723, 0, 0), (0, 892, 8387715, 0, 0), (0, 1401, 8387206, 0, 0), (0, 9593, 8379014, 0, 0), (0, 34169, 8354438, 0, 0), (0, 66937, 8321670, 0, 0), (0, 58745, 8329862, 0, 0), (0, 6854, 8381753, 0, 0), (0, 13689, 8374918, 0, 0), (0, 2900, 8385707, 0, 0), (0, 2932, 8385675, 0, 0), (0, 2940, 8385667, 0, 0), (0, 10950, 8377657, 0, 0), (0, 5497, 8383110, 0, 0), (0, 38265, 8350342, 0, 0), (0, 71033, 8317574, 0, 0), (0, 27334, 8361273, 0, 0), (0, 54649, 8333958, 0, 0), (0, 43718, 8344889, 0, 0), (0, 21881, 8366726, 0, 0), (0, 87417, 8301190, 0, 0), (0, 109254, 8279353, 0, 0), (2, 14, 87417, 155, 156), (2, 14, 21881, 154, 157), (2, 15, 43718, 153, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 8333958, 152, 159), (2, 12, 8361273, 151, 160), (2, 12, 71033, 150, 161), (2, 12, 38265, 149, 162), (2, 12, 5497, 148, 163), (2, 13, 10950, 147, 164), (2, 11, 2940, 146, 165), (2, 11, 2932, 145, 166), (2, 11, 2900, 144, 167), (2, 11, 8374918, 143, 168), (2, 10, 8381753, 142, 169), (2, 10, 58745, 141, 170), (2, 10, 66937, 140, 171), (2, 10, 34169, 139, 172), (2, 10, 9593, 138, 173), (2, 10, 1401, 137, 174), (2, 9, 892, 136, 175), (2, 9, 884, 135, 176), (2, 9, 852, 134, 177), (2, 9, 8385158, 133, 178), (2, 8, 8386873, 132, 179), (2, 8, 57721, 131, 180), (2, 8, 14713, 130, 181), (2, 8, 65913, 129, 182), (2, 8, 33145, 128, 183), (2, 8, 8569, 127, 184), (2, 8, 2425, 126, 185), (2, 8, 377, 125, 186), (2, 12, 8060, 124, 187), (2, 12, 8052, 123, 188), (2, 12, 8020, 122, 189), (2, 13, 16252, 121, 190)]
private def nd_6 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 16244, 120, 191), (2, 13, 16212, 119, 192), (2, 14, 32636, 118, 193), (2, 14, 32628, 117, 194), (2, 14, 32596, 116, 195), (2, 7, 220, 115, 196), (2, 7, 228, 114, 197), (2, 7, 212, 113, 198), (2, 7, 8387718, 112, 199), (2, 3, 201, 111, 200), (2, 4, 217, 110, 201), (2, 5, 249, 109, 202), (2, 2, 92, 108, 203), (2, 15, 65532, 107, 204), (2, 16, 131068, 106, 205), (2, 2, 84, 105, 206), (0, 1005, 8387602, 0, 0), (0, 69, 8388538, 0, 0), (0, 101, 8388506, 0, 0), (0, 965, 8387642, 0, 0), (0, 977, 8387630, 0, 0), (0, 77, 8388530, 0, 0), (0, 1001, 8387606, 0, 0), (0, 209, 8388398, 0, 0), (0, 241, 8388366, 0, 0), (0, 849, 8387758, 0, 0), (0, 109, 8388498, 0, 0), (0, 841, 8387634, 0, 0), (2, 3, 109, 218, 219), (2, 3, 201, 111, 220), (2, 7, 8387758, 217, 221), (2, 5, 241, 216, 222)]
private def nd_7 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 209, 215, 223), (2, 2, 8387606, 214, 224), (2, 3, 77, 213, 225), (2, 2, 8387630, 212, 226), (2, 0, 965, 211, 227), (2, 0, 101, 210, 228), (2, 0, 69, 209, 229), (2, 4, 8387602, 208, 230), (2, 1, 8257579, 207, 231), (2, 6, 8126530, 104, 232), (2, 6, 262210, 103, 233), (2, 6, 114754, 102, 234), (2, 6, 28738, 101, 235), (2, 6, 7234, 100, 236), (2, 6, 1858, 99, 237), (2, 6, 482, 98, 238), (2, 6, 74, 97, 239), (2, 6, 4194368, 96, 240), (2, 6, 66, 95, 241), (2, 2, 100, 94, 242), (2, 2, 8387590, 93, 243), (2, 0, 193, 92, 244), (2, 2, 68, 91, 245), (2, 1, 8387594, 90, 246), (2, 0, 8388097, 89, 247), (2, 0, 7864385, 88, 248), (2, 0, 57409, 87, 249), (2, 0, 14401, 86, 250), (2, 0, 3649, 85, 251), (2, 0, 6291521, 84, 252), (2, 0, 2097217, 83, 253), (2, 0, 524353, 82, 254)]
private def nd_8 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 0, 32833, 81, 255), (2, 0, 8257, 80, 256), (2, 0, 2113, 79, 257), (2, 0, 577, 78, 258), (2, 0, 65, 77, 259), (2, 7, 8126660, 76, 260), (2, 7, 4194500, 75, 261), (2, 7, 196, 74, 262), (2, 3, 8388105, 73, 263), (2, 3, 7864393, 72, 264), (2, 3, 57417, 71, 265), (2, 3, 14409, 70, 266), (2, 3, 3657, 69, 267), (2, 3, 6291529, 68, 268), (2, 3, 2097225, 67, 269), (2, 3, 524361, 66, 270), (2, 3, 32841, 65, 271), (2, 3, 8265, 64, 272), (2, 3, 2121, 63, 273), (2, 3, 585, 62, 274), (2, 3, 73, 61, 275), (2, 8, 8126916, 60, 276), (2, 8, 4194756, 59, 277), (2, 8, 452, 58, 278), (2, 4, 8388121, 57, 279), (2, 4, 7864409, 56, 280), (2, 4, 57433, 55, 281), (2, 4, 14425, 54, 282), (2, 4, 3673, 53, 283), (2, 4, 6291545, 52, 284), (2, 4, 2097241, 51, 285), (2, 4, 524377, 50, 286)]
private def nd_9 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 4, 32857, 49, 287), (2, 4, 8281, 48, 288), (2, 4, 2137, 47, 289), (2, 4, 601, 46, 290), (2, 4, 89, 45, 291), (2, 9, 8127428, 44, 292), (2, 9, 4195268, 43, 293), (2, 9, 964, 42, 294), (2, 5, 8388153, 41, 295), (2, 5, 7864441, 40, 296), (2, 5, 57465, 39, 297), (2, 5, 14457, 38, 298), (2, 5, 3705, 37, 299), (2, 5, 6291577, 36, 300), (2, 5, 2097273, 35, 301), (2, 5, 524409, 34, 302), (2, 5, 98425, 33, 303), (2, 5, 32889, 32, 304), (2, 5, 8313, 31, 305), (2, 5, 2169, 30, 306), (2, 5, 633, 29, 307), (2, 5, 121, 28, 308), (2, 10, 8128452, 27, 309), (2, 10, 4196292, 26, 310), (2, 10, 1988, 25, 311), (2, 11, 8130500, 24, 312), (2, 11, 4198340, 23, 313), (2, 11, 4036, 22, 314), (2, 12, 8134596, 21, 315), (2, 12, 4202436, 20, 316), (2, 12, 8132, 19, 317), (2, 13, 8142788, 18, 318)]
private def nd_10 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 13, 4210628, 17, 319), (2, 13, 16324, 16, 320), (2, 14, 8159172, 15, 321), (2, 14, 4227012, 14, 322), (2, 14, 32708, 13, 323), (2, 15, 8191940, 12, 324), (2, 15, 4259780, 11, 325), (2, 15, 65476, 10, 326), (2, 16, 8257476, 9, 327), (2, 16, 4325316, 8, 328), (2, 16, 131012, 7, 329), (2, 17, 262076, 6, 330), (2, 18, 524220, 5, 331), (2, 19, 1048508, 4, 332), (2, 20, 2097084, 3, 333), (2, 1, 8388514, 2, 334), (2, 21, 4194236, 1, 335), (2, 22, 8388540, 0, 336)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5, nd_6, nd_7, nd_8, nd_9, nd_10]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 23) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 23) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 23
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
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 23) (hI : Inv m d)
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
    (List.range 23).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 23).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 23).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 23) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 23, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 23, (∀ w ∈ m x, w < 23 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 159 337 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 159 337 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30992

theorem PEqualNP.Outside.L_lib_30992 : let N : List (List ℕ) := [[1, 3], [2, 6], [0, 7], [1, 4], [2, 5], [1, 2], [0, 2], [0, 8], [1, 9], [0, 10], [1, 11], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [0, 1]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 17 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30992.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
