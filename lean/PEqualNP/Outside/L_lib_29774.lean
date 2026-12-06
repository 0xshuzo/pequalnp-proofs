import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29774

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 8], [6, 13], [0, 7], [4, 11], [1, 5], [1, 12], [2, 7], [0, 14], [3, 9], [4, 10], [3, 4], [4, 5], [1, 6], [6, 7], [0, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 87, 1, 0, 88, 22, 23, 87, 89, 90, 91, 50, 51, 87, 0]), (6, [92, 93, 0, 94, 95, 96, 0, 0, 97, 98, 99, 100, 101, 102, 2]), (10, [103, 3, 103, 0, 0, 104, 105, 106, 103, 103, 0, 107, 108, 109, 21]), (13, [110, 111, 4, 112, 113, 114, 0, 0, 115, 116, 117, 118, 119, 0, 20]), (1, [120, 0, 5, 121, 122, 123, 0, 12, 124, 125, 126, 127, 128, 0, 19]), (2, [0, 6, 0, 129, 130, 131, 132, 0, 10, 11, 133, 134, 135, 136, 137]), (4, [138, 0, 138, 7, 0, 0, 139, 140, 138, 138, 138, 8, 141, 142, 9]), (7, [0, 143, 144, 145, 145, 146, 143, 0, 147, 148, 149, 150, 151, 152, 0]), (7, [0, 143, 144, 145, 153, 146, 143, 0, 147, 148, 149, 153, 151, 152, 0]), (7, [0, 154, 144, 155, 156, 157, 154, 0, 158, 159, 160, 161, 162, 163, 0]), (0, [0, 164, 165, 0, 166, 167, 168, 169, 0, 170, 171, 172, 173, 174, 175]), (8, [176, 177, 176, 0, 178, 179, 180, 181, 0, 0, 182, 183, 184, 185, 186]), (2, [0, 13, 0, 187, 188, 189, 190, 0, 17, 18, 191, 192, 193, 136, 137]), (4, [138, 0, 138, 14, 0, 0, 194, 140, 138, 138, 138, 15, 195, 142, 16]), (7, [0, 196, 144, 145, 145, 146, 143, 0, 147, 148, 149, 150, 151, 152, 0]), (7, [0, 196, 144, 145, 153, 146, 143, 0, 147, 148, 149, 153, 151, 152, 0]), (7, [0, 196, 144, 155, 197, 157, 154, 0, 158, 159, 160, 161, 162, 163, 0]), (0, [0, 198, 165, 0, 199, 200, 201, 169, 0, 202, 203, 204, 205, 174, 206]), (8, [176, 207, 176, 0, 208, 209, 210, 181, 0, 0, 211, 212, 213, 185, 214]), (7, [0, 215, 144, 216, 156, 217, 218, 0, 219, 220, 221, 222, 223, 224, 0]), (7, [0, 215, 144, 225, 156, 226, 227, 0, 219, 220, 221, 228, 229, 224, 0]), (7, [0, 230, 144, 231, 232, 233, 230, 0, 219, 220, 234, 235, 236, 237, 0]), (11, [238, 239, 238, 238, 0, 0, 240, 239, 238, 238, 238, 0, 241, 239, 239]), (11, [242, 239, 242, 242, 0, 0, 24, 239, 242, 242, 242, 0, 37, 239, 239]), (13, [243, 111, 25, 244, 113, 245, 0, 0, 246, 116, 247, 248, 249, 0, 36]), (4, [250, 0, 250, 250, 0, 0, 139, 26, 250, 250, 250, 250, 141, 251, 33]), (1, [252, 0, 27, 253, 122, 254, 0, 30, 255, 125, 256, 257, 258, 0, 259]), (12, [260, 0, 260, 260, 260, 260, 0, 28, 260, 260, 260, 260, 0, 261, 29]), (6, [262, 263, 0, 264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 272, 273]), (6, [262, 263, 0, 264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 272, 274]), (12, [260, 0, 260, 260, 260, 260, 0, 31, 260, 260, 260, 260, 0, 261, 32]), (6, [262, 263, 0, 264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 272, 273])]
private def br_1 : List (Nat × List Nat) := [(6, [262, 263, 0, 264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 272, 274]), (2, [0, 34, 0, 275, 276, 277, 278, 0, 279, 280, 281, 282, 283, 284, 132]), (7, [0, 154, 35, 285, 286, 157, 154, 0, 287, 288, 289, 290, 162, 163, 0]), (6, [291, 292, 0, 293, 294, 266, 0, 0, 295, 296, 297, 298, 271, 299, 300]), (7, [0, 301, 302, 225, 286, 303, 227, 0, 287, 288, 304, 228, 305, 301, 0]), (13, [243, 111, 38, 244, 113, 306, 0, 0, 246, 116, 247, 248, 307, 0, 49]), (4, [250, 0, 250, 250, 0, 0, 139, 39, 250, 250, 250, 250, 141, 251, 46]), (1, [252, 0, 40, 253, 122, 308, 0, 43, 255, 125, 256, 257, 258, 0, 259]), (5, [309, 0, 309, 309, 309, 0, 310, 41, 309, 309, 309, 309, 0, 311, 42]), (6, [312, 313, 0, 314, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 322]), (6, [312, 313, 0, 314, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 274]), (5, [309, 0, 309, 309, 309, 0, 323, 44, 309, 309, 309, 309, 0, 311, 45]), (6, [312, 313, 0, 314, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 322]), (6, [312, 313, 0, 314, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 274]), (2, [0, 47, 0, 275, 276, 277, 278, 0, 279, 280, 281, 282, 283, 284, 132]), (7, [0, 154, 48, 155, 286, 157, 154, 0, 287, 288, 324, 161, 162, 163, 0]), (6, [291, 292, 0, 293, 294, 266, 0, 0, 295, 296, 297, 325, 271, 299, 300]), (7, [0, 301, 302, 225, 286, 326, 227, 0, 287, 288, 304, 228, 229, 301, 0]), (3, [327, 328, 327, 0, 0, 329, 330, 328, 327, 327, 327, 0, 331, 328, 328]), (11, [332, 239, 332, 332, 0, 0, 333, 239, 332, 332, 332, 0, 52, 239, 239]), (3, [334, 328, 334, 0, 0, 53, 335, 328, 334, 334, 334, 0, 70, 328, 328]), (4, [336, 0, 336, 336, 0, 0, 337, 54, 336, 336, 336, 336, 338, 62, 68]), (13, [339, 111, 55, 340, 113, 341, 0, 0, 342, 116, 247, 343, 344, 0, 345]), (1, [346, 0, 56, 347, 122, 308, 0, 59, 348, 125, 256, 349, 350, 0, 351]), (5, [352, 0, 352, 352, 352, 0, 353, 57, 352, 352, 352, 352, 0, 354, 58]), (6, [312, 313, 0, 355, 315, 266, 0, 0, 316, 317, 318, 356, 320, 321, 357]), (6, [312, 313, 0, 355, 315, 266, 0, 0, 316, 317, 318, 356, 320, 321, 358]), (5, [352, 0, 352, 352, 352, 0, 359, 60, 352, 352, 352, 352, 0, 354, 61]), (6, [312, 313, 0, 355, 315, 266, 0, 0, 316, 317, 318, 356, 320, 321, 357]), (6, [312, 313, 0, 355, 315, 266, 0, 0, 316, 317, 318, 356, 320, 321, 358]), (1, [346, 0, 63, 347, 122, 360, 0, 361, 348, 125, 256, 349, 362, 0, 363]), (13, [364, 111, 364, 364, 364, 306, 0, 0, 364, 364, 364, 364, 64, 0, 67])]
private def br_2 : List (Nat × List Nat) := [(5, [352, 0, 352, 352, 352, 0, 365, 366, 352, 352, 352, 352, 0, 65, 366]), (6, [367, 368, 0, 369, 370, 371, 0, 0, 372, 373, 374, 375, 376, 66, 377]), (12, [272, 0, 272, 272, 272, 272, 0, 272, 272, 272, 272, 272, 0, 378, 272]), (7, [0, 379, 380, 381, 286, 382, 379, 0, 287, 288, 383, 384, 385, 301, 0]), (7, [0, 154, 69, 386, 286, 157, 154, 0, 287, 288, 387, 161, 162, 163, 0]), (6, [291, 292, 0, 293, 294, 266, 0, 0, 295, 296, 297, 325, 271, 299, 388]), (4, [336, 0, 336, 336, 0, 0, 337, 71, 336, 336, 336, 336, 141, 79, 85]), (13, [339, 111, 72, 340, 113, 341, 0, 0, 342, 116, 247, 389, 344, 0, 345]), (1, [346, 0, 73, 347, 122, 308, 0, 76, 348, 125, 256, 390, 350, 0, 351]), (5, [352, 0, 352, 352, 352, 0, 353, 74, 352, 352, 352, 352, 0, 354, 75]), (6, [312, 313, 0, 391, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 357]), (6, [312, 313, 0, 391, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 358]), (5, [352, 0, 352, 352, 352, 0, 359, 77, 352, 352, 352, 352, 0, 354, 78]), (6, [312, 313, 0, 391, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 357]), (6, [312, 313, 0, 391, 315, 266, 0, 0, 316, 317, 318, 319, 320, 321, 358]), (1, [346, 0, 80, 347, 122, 360, 0, 361, 348, 125, 256, 390, 362, 0, 363]), (13, [364, 111, 364, 364, 364, 306, 0, 0, 364, 364, 364, 364, 81, 0, 84]), (5, [352, 0, 352, 352, 352, 0, 365, 366, 352, 352, 352, 352, 0, 82, 366]), (6, [367, 368, 0, 392, 370, 371, 0, 0, 372, 373, 374, 393, 376, 83, 377]), (12, [272, 0, 272, 272, 272, 272, 0, 272, 272, 272, 272, 272, 0, 394, 272]), (7, [0, 379, 380, 395, 286, 382, 379, 0, 287, 288, 396, 384, 385, 301, 0]), (7, [0, 154, 86, 397, 286, 157, 154, 0, 287, 288, 398, 161, 162, 163, 0]), (6, [291, 292, 0, 293, 294, 266, 0, 0, 295, 296, 297, 325, 271, 299, 388])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(24706, 8061), (24722, 8045), (25490, 6253), (25234, 6509), (25746, 6509), (91, 16516), (66, 16516), (90, 16516), (82, 16516), (98, 16516), (346, 16516), (594, 16516), (1106, 16516), (2130, 16516), (4162, 16516), (8258, 16516), (16602, 1797), (24730, 5989), (24730, 1861), (16474, 1925), (24730, 8037), (24730, 5957), (16474, 10117), (8219, 16516), (8194, 24573), (8218, 16516), (8210, 24557), (8226, 16516), (8474, 16516), (8722, 23021), (9218, 23549), (10258, 16516)]
private def lf_1 : List (Nat × Nat) := [(12290, 16516), (27, 16516), (26, 16516), (18, 24557), (34, 16516), (282, 16516), (530, 23021), (1026, 23549), (2066, 16516), (4098, 16516), (9107, 22636), (10115, 22652), (8347, 20580), (8347, 16452), (9107, 23660), (8347, 22628), (8347, 20548), (219, 8196), (219, 16388), (18666, 1813), (26794, 1877), (18538, 1941), (26794, 5973), (18666, 10005), (194, 3869), (16475, 132), (18243, 2204), (226, 3869), (1986, 2077), (1730, 2333), (1218, 2845), (2274, 1821)]
private def lf_2 : List (Nat × Nat) := [(4290, 3869), (8386, 3869), (18243, 2196), (194, 20253), (2282, 18197), (8338, 24429), (226, 20253), (1986, 18461), (1730, 18717), (1218, 19229), (2274, 18205), (4290, 20253), (8386, 20253), (8323, 24444), (16602, 5), (8339, 24428), (24730, 4197), (24730, 69), (16474, 133), (8851, 22892), (9347, 23420), (24730, 6245), (24730, 4165), (16602, 8197), (24707, 8060), (16602, 261), (8579, 24188), (8595, 24172), (24730, 4453), (24730, 325), (16474, 389), (9603, 23164)]
private def lf_3 : List (Nat × Nat) := [(24730, 6501), (24730, 4421), (16602, 8453), (24963, 7804), (915, 22636), (1923, 22652), (155, 20580), (155, 16452), (915, 23660), (155, 22628), (155, 20548), (18602, 1877), (18602, 5973), (130, 24445), (146, 24429), (131, 24444), (147, 24428), (16538, 4197), (16538, 69), (659, 22892), (1155, 23420), (16538, 6245), (16538, 4165), (16515, 8060), (387, 24188), (403, 24172), (16538, 4453), (16538, 325), (1411, 23164), (16538, 6501), (16538, 4421), (16771, 7804)]
private def lf_4 : List (Nat × Nat) := [(8322, 24445), (17171, 6380), (16411, 4324), (16411, 196), (9106, 22637), (8850, 22893), (9346, 23421), (16411, 6372), (16411, 4292), (16475, 8324), (25363, 6380), (24603, 4324), (24603, 196), (24603, 6372), (24603, 4292), (194, 18181), (218, 18181), (210, 18181), (226, 18181), (9362, 22893), (2258, 18181), (4290, 18181), (8386, 18181), (16610, 3853), (26762, 6005), (24738, 3917), (24738, 8013), (16578, 3853), (8219, 16580), (8218, 16580), (8226, 20429), (8474, 16580)]
private def lf_5 : List (Nat × Nat) := [(9234, 23021), (10258, 16580), (12290, 20429), (16578, 3869), (16578, 12061), (27, 16580), (26, 16580), (34, 20445), (282, 16580), (1042, 23021), (2066, 16580), (4098, 20445), (18474, 1941), (16578, 7997), (16578, 16189), (851, 22700), (66, 24509), (2122, 22453), (82, 24493), (98, 20381), (850, 22701), (594, 22957), (1106, 22957), (2114, 22461), (4162, 20381), (8258, 24509), (16450, 8125), (16450, 3997), (9107, 6252), (10411, 16468), (8347, 4196), (8347, 68)]
private def lf_6 : List (Nat × Nat) := [(10411, 18260), (10411, 18004), (10411, 17492), (8347, 6244), (8347, 4164), (16578, 8196), (2250, 18197), (8338, 8045), (9106, 6253), (8850, 6509), (3274, 17173), (2242, 18205), (91, 132), (66, 20381), (90, 132), (82, 132), (346, 132), (594, 132), (1106, 132), (2114, 18333), (8258, 20381), (16450, 132), (8322, 8061), (24603, 132), (8354, 3917), (9362, 6509), (12418, 3917), (8226, 24525), (12290, 16580), (34, 24541), (16578, 3901), (30858, 1909)]
private def lf_7 : List (Nat × Nat) := [(16578, 12093), (851, 18604), (66, 20413), (2154, 18325), (82, 20397), (850, 18605), (594, 18861), (1106, 18861), (2146, 18333), (4162, 20413), (8258, 20413), (16450, 4029), (22666, 1909), (3306, 17173), (2130, 132), (8354, 8013), (18642, 1805), (24714, 6005), (26770, 5997), (26770, 1869), (26770, 5965), (20674, 3853), (28802, 3917), (20674, 1805), (28802, 1869), (20674, 3869), (28802, 3933), (24746, 5973), (8219, 20676), (8218, 20676), (8226, 24541), (8474, 20676)]
private def lf_8 : List (Nat × Nat) := [(10258, 22509), (12290, 20381), (28674, 3997), (27, 20676), (26, 20676), (282, 20676), (2066, 22509), (4098, 20381), (20482, 3997), (20674, 3901), (28802, 3965), (20674, 12093), (106, 18325), (2130, 18349), (20546, 4029), (20546, 3997), (20610, 3965), (34, 32733), (20610, 12125), (4098, 28637), (20482, 12253), (20674, 12061), (12290, 20477), (12290, 20413), (851, 26796), (66, 28605), (106, 26517), (82, 28589), (98, 28573), (850, 26797), (594, 27053), (1106, 27053)]
private def lf_9 : List (Nat × Nat) := [(2130, 26541), (4162, 28605), (20546, 12221), (16618, 14101), (194, 28445), (28674, 132), (234, 26389), (226, 28445), (1258, 25365), (2274, 26397), (4290, 28445), (234, 18197), (1258, 17173), (20546, 132), (10258, 22477), (2066, 22477), (4170, 18357), (4170, 26549), (2146, 26525), (18666, 14101), (4298, 26389), (5322, 25365), (4298, 18197), (5322, 17173)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 87 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 87
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 6 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 21 (extend g_s2 10 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16602) (b := 1797) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 16602) (b := 1797) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24730) (b := 5989) sub' (by decide)
  · exact good_sound (a := 24730) (b := 1861) sub' (by decide)
  · exact good_sound (a := 16474) (b := 1925) sub' (by decide)
  · exact good_sound (a := 16602) (b := 1797) sub' (by decide)
  · exact good_sound (a := 16602) (b := 1797) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24730) (b := 8037) sub' (by decide)
  · exact good_sound (a := 24730) (b := 5957) sub' (by decide)
  · exact good_sound (a := 16474) (b := 10117) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_1

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 91) (b := 16516) sub' (by decide)
  · exact good_sound (a := 66) (b := 16516) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 16516) sub' (by decide)
  · exact good_sound (a := 82) (b := 16516) sub' (by decide)
  · exact good_sound (a := 98) (b := 16516) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 346) (b := 16516) sub' (by decide)
  · exact good_sound (a := 594) (b := 16516) sub' (by decide)
  · exact good_sound (a := 1106) (b := 16516) sub' (by decide)
  · exact good_sound (a := 2130) (b := 16516) sub' (by decide)
  · exact good_sound (a := 4162) (b := 16516) sub' (by decide)
  · exact good_sound (a := 8258) (b := 16516) sub' (by decide)
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 22 (extend g_0 14 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 14 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 24 (extend g_s3 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 37 (extend g_s3 11 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 24 _ sub' cert_3
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact good_sound (a := 16578) (b := 3853) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 37 _ sub' cert_4
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 50 (extend g_0 14 11) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 14 12

private def g_s5 : Graph := extend g_s4 11 12

private def g_s6 : Graph := extend g_s5 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 54 (extend g_s6 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 62 (extend g_s6 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 68 (extend g_s6 4 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 28802) (b := 3933) sub' (by decide)
  · exact sound deg 5 54 _ sub' cert_6
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 24746) (b := 5973) sub' (by decide)
  · exact sound deg 6 62 _ sub' cert_7
  · exact sound deg 3 68 _ sub' cert_8

private def g_s7 : Graph := extend g_s5 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 71 (extend g_s7 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 79 (extend g_s7 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 85 (extend g_s7 4 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 28802) (b := 3933) sub' (by decide)
  · exact sound deg 5 71 _ sub' cert_9
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3869) sub' (by decide)
  · exact good_sound (a := 26794) (b := 5973) sub' (by decide)
  · exact sound deg 6 79 _ sub' cert_10
  · exact sound deg 3 85 _ sub' cert_11

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20674) (b := 1805) sub' (by decide)
  · exact good_sound (a := 24714) (b := 6005) sub' (by decide)
  · exact good_sound (a := 20674) (b := 1805) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 28802) (b := 1869) sub' (by decide)
  · exact good_sound (a := 24714) (b := 6005) sub' (by decide)
  · exact good_sound (a := 20674) (b := 1805) sub' (by decide)
  · exact good_sound (a := 20674) (b := 1805) sub' (by decide)
  · exact good_sound (a := 20674) (b := 1805) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 24714) (b := 6005) sub' (by decide)
  · exact good_sound (a := 24714) (b := 6005) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 28802) (b := 3917) sub' (by decide)
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact good_sound (a := 20674) (b := 3853) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)
  · exact good_sound (a := 26762) (b := 6005) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 24706) (b := 8061) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 24722) (b := 8045) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_2
  · exact node_3 deg sub'
  · exact good_sound (a := 24706) (b := 8061) sub' (by decide)
  · exact good_sound (a := 25490) (b := 6253) sub' (by decide)
  · exact good_sound (a := 25234) (b := 6509) sub' (by decide)
  · exact good_sound (a := 25746) (b := 6509) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_5
  · exact node_4 deg sub'
  · exact good_sound (a := 24706) (b := 8061) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29774

theorem PEqualNP.Outside.L_lib_29774 : let N : List (List ℕ) := [[3, 8], [6, 13], [0, 7], [4, 11], [1, 5], [1, 12], [2, 7], [0, 14], [3, 9], [4, 10], [3, 4], [4, 5], [1, 6], [6, 7], [0, 3]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29774.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
