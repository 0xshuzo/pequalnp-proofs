import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30198

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [6, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 87, 1, 87, 44, 0, 86, 88, 89, 87, 87, 87, 87, 90]), (14, [2, 3, 91, 6, 91, 0, 0, 41, 92, 93, 91, 91, 91, 91, 0]), (9, [94, 0, 0, 95, 96, 97, 98, 99, 99, 0, 100, 101, 102, 103, 104]), (1, [105, 0, 0, 0, 106, 107, 4, 108, 108, 108, 109, 110, 111, 112, 113]), (0, [0, 0, 114, 114, 114, 114, 5, 0, 115, 116, 117, 118, 119, 120, 121]), (5, [0, 122, 123, 123, 124, 0, 0, 122, 125, 126, 127, 128, 129, 130, 131]), (1, [105, 0, 0, 0, 7, 107, 132, 108, 108, 108, 20, 23, 26, 34, 133]), (13, [134, 135, 136, 8, 135, 14, 0, 135, 135, 135, 137, 138, 135, 0, 0]), (3, [9, 12, 139, 0, 0, 0, 140, 13, 141, 142, 143, 144, 145, 146, 147]), (0, [0, 0, 148, 148, 10, 149, 11, 0, 150, 151, 152, 153, 154, 155, 156]), (5, [0, 122, 157, 157, 158, 0, 0, 122, 159, 160, 161, 162, 163, 164, 165]), (5, [0, 166, 157, 157, 166, 0, 0, 166, 166, 166, 167, 168, 166, 166, 166]), (0, [0, 0, 149, 149, 169, 149, 170, 0, 171, 172, 173, 174, 175, 176, 177]), (0, [0, 0, 149, 149, 169, 149, 170, 0, 171, 172, 173, 174, 175, 176, 177]), (3, [15, 18, 139, 0, 0, 0, 140, 19, 141, 142, 143, 144, 178, 179, 147]), (0, [0, 0, 148, 148, 16, 149, 17, 0, 150, 151, 152, 153, 180, 181, 156]), (5, [0, 122, 157, 157, 158, 0, 0, 122, 159, 160, 161, 162, 163, 182, 165]), (5, [0, 166, 157, 157, 166, 0, 0, 166, 166, 166, 167, 168, 166, 166, 166]), (0, [0, 0, 149, 149, 169, 149, 170, 0, 171, 172, 173, 174, 175, 183, 177]), (0, [0, 0, 149, 149, 169, 149, 170, 0, 171, 172, 173, 174, 175, 183, 177]), (11, [184, 185, 186, 0, 0, 187, 188, 185, 185, 185, 185, 0, 21, 22, 189]), (4, [190, 191, 192, 192, 0, 0, 193, 191, 194, 195, 191, 191, 0, 196, 197]), (12, [198, 199, 200, 200, 200, 0, 201, 199, 202, 203, 199, 199, 0, 0, 204]), (11, [205, 206, 186, 0, 0, 207, 208, 206, 206, 206, 185, 0, 24, 25, 209]), (4, [210, 211, 212, 212, 0, 0, 213, 211, 214, 215, 216, 211, 0, 217, 218]), (12, [219, 220, 221, 221, 221, 0, 222, 220, 223, 224, 225, 220, 0, 0, 226]), (0, [0, 0, 227, 227, 227, 227, 27, 0, 228, 229, 230, 231, 29, 32, 232]), (3, [28, 233, 234, 0, 0, 0, 235, 233, 236, 237, 238, 239, 233, 240, 241]), (5, [0, 242, 243, 243, 166, 0, 0, 242, 242, 242, 167, 168, 242, 242, 242]), (3, [30, 175, 234, 0, 0, 0, 235, 175, 236, 237, 238, 239, 31, 240, 241]), (5, [0, 122, 243, 243, 244, 0, 0, 122, 245, 246, 247, 248, 163, 164, 249]), (9, [94, 0, 0, 250, 251, 97, 252, 99, 99, 0, 253, 254, 250, 250, 255])]
private def br_1 : List (Nat × List Nat) := [(3, [256, 176, 234, 0, 0, 0, 235, 176, 236, 237, 238, 239, 33, 240, 241]), (9, [94, 0, 0, 250, 251, 97, 252, 99, 99, 0, 253, 254, 250, 250, 255]), (0, [0, 0, 257, 257, 257, 257, 35, 0, 258, 259, 260, 261, 262, 37, 263]), (3, [36, 264, 265, 0, 0, 0, 266, 264, 267, 268, 269, 270, 233, 264, 271]), (5, [0, 272, 273, 273, 166, 0, 0, 272, 272, 272, 167, 168, 242, 272, 272]), (5, [0, 122, 273, 273, 274, 0, 0, 122, 275, 276, 277, 278, 279, 38, 280]), (3, [164, 176, 265, 0, 0, 0, 266, 176, 267, 268, 269, 270, 39, 40, 271]), (9, [94, 0, 0, 250, 251, 97, 281, 99, 99, 0, 253, 254, 250, 250, 255]), (9, [94, 0, 0, 282, 283, 97, 281, 99, 99, 0, 284, 285, 286, 282, 255]), (1, [105, 0, 0, 0, 106, 107, 42, 108, 108, 108, 109, 110, 111, 112, 113]), (0, [0, 0, 114, 114, 114, 114, 43, 0, 115, 116, 117, 118, 119, 120, 121]), (5, [0, 122, 123, 123, 124, 0, 0, 122, 125, 126, 127, 128, 129, 130, 131]), (14, [45, 46, 91, 51, 91, 0, 0, 81, 92, 93, 91, 91, 91, 91, 0]), (9, [94, 0, 0, 95, 96, 287, 288, 99, 99, 0, 100, 101, 102, 103, 104]), (1, [105, 0, 0, 0, 106, 47, 49, 108, 108, 108, 109, 110, 111, 112, 113]), (3, [289, 290, 291, 0, 0, 0, 48, 290, 292, 293, 294, 295, 296, 297, 298]), (9, [94, 0, 0, 95, 299, 287, 300, 99, 99, 0, 301, 302, 303, 304, 305]), (0, [0, 0, 114, 114, 114, 114, 50, 0, 115, 116, 117, 118, 119, 120, 121]), (5, [0, 122, 123, 123, 124, 0, 0, 122, 125, 126, 127, 128, 129, 130, 131]), (9, [94, 0, 0, 95, 52, 306, 306, 99, 99, 0, 53, 60, 79, 80, 305]), (3, [307, 308, 309, 0, 0, 0, 299, 290, 290, 290, 310, 311, 312, 313, 314]), (2, [315, 316, 0, 0, 317, 318, 319, 54, 320, 321, 0, 322, 323, 324, 325]), (11, [326, 55, 186, 0, 0, 327, 327, 328, 328, 328, 328, 0, 58, 59, 329]), (3, [330, 331, 332, 0, 0, 0, 301, 290, 290, 290, 56, 57, 333, 334, 335]), (1, [336, 0, 0, 0, 143, 294, 294, 337, 337, 337, 185, 338, 238, 269, 339]), (1, [340, 0, 0, 0, 144, 295, 295, 341, 341, 341, 185, 185, 239, 270, 342]), (4, [343, 344, 345, 345, 0, 0, 346, 347, 347, 347, 347, 347, 0, 348, 349]), (12, [350, 351, 352, 352, 352, 0, 353, 354, 354, 354, 354, 354, 0, 0, 355]), (3, [356, 357, 358, 0, 0, 0, 302, 290, 290, 290, 359, 61, 360, 361, 362]), (1, [340, 0, 0, 0, 144, 295, 295, 341, 341, 341, 62, 63, 239, 270, 342]), (10, [363, 364, 365, 0, 366, 367, 367, 364, 364, 364, 0, 0, 368, 369, 370]), (10, [371, 372, 365, 0, 373, 374, 375, 64, 376, 377, 0, 0, 378, 379, 380])]
private def br_2 : List (Nat × List Nat) := [(2, [381, 382, 0, 0, 383, 384, 385, 65, 386, 387, 0, 72, 388, 389, 390]), (8, [391, 66, 0, 392, 393, 394, 394, 395, 0, 0, 396, 69, 397, 398, 399]), (11, [205, 206, 186, 0, 0, 400, 400, 206, 206, 206, 185, 0, 67, 68, 401]), (4, [402, 403, 212, 212, 0, 0, 404, 211, 214, 405, 216, 211, 0, 406, 218]), (12, [407, 408, 221, 221, 221, 0, 409, 220, 223, 410, 225, 220, 0, 0, 411]), (11, [205, 206, 186, 0, 0, 400, 400, 206, 206, 206, 185, 0, 70, 71, 401]), (4, [402, 403, 212, 212, 0, 0, 404, 211, 214, 405, 216, 211, 0, 406, 218]), (12, [407, 408, 221, 221, 221, 0, 409, 220, 223, 410, 225, 220, 0, 0, 411]), (8, [391, 73, 0, 392, 393, 394, 394, 395, 0, 0, 396, 76, 397, 398, 399]), (11, [205, 206, 412, 0, 0, 400, 400, 206, 206, 206, 185, 0, 74, 75, 401]), (4, [402, 403, 212, 212, 0, 0, 404, 211, 214, 405, 216, 211, 0, 406, 218]), (12, [407, 408, 221, 221, 221, 0, 409, 220, 223, 410, 225, 220, 0, 0, 411]), (11, [205, 206, 412, 0, 0, 400, 400, 206, 206, 206, 185, 0, 77, 78, 401]), (4, [402, 403, 212, 212, 0, 0, 404, 211, 214, 405, 216, 211, 0, 406, 218]), (12, [407, 408, 221, 221, 221, 0, 409, 220, 223, 410, 225, 220, 0, 0, 411]), (3, [413, 414, 415, 0, 0, 0, 303, 296, 296, 296, 416, 417, 296, 418, 419]), (3, [420, 421, 422, 0, 0, 0, 304, 297, 297, 297, 423, 424, 296, 297, 425]), (9, [94, 0, 0, 95, 426, 287, 82, 99, 99, 0, 427, 428, 429, 430, 431]), (3, [432, 433, 434, 0, 0, 0, 83, 290, 290, 290, 435, 436, 296, 297, 298]), (5, [0, 437, 438, 438, 439, 0, 0, 84, 440, 441, 442, 443, 444, 281, 445]), (0, [0, 0, 446, 85, 446, 446, 122, 0, 447, 448, 446, 446, 449, 450, 451]), (1, [105, 0, 0, 0, 149, 452, 114, 114, 114, 114, 453, 454, 227, 257, 455]), (9, [456, 0, 0, 95, 457, 287, 458, 459, 459, 0, 460, 461, 462, 463, 464])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(15444, 939), (15700, 171), (15956, 171), (31828, 939), (31764, 1003), (32020, 235), (32276, 235), (124, 897), (15446, 937), (108, 29585), (12380, 929), (31767, 1000), (124, 896), (108, 32657), (108, 31633), (124, 29569), (124, 25473), (124, 17281), (124, 899), (108, 29586), (12380, 931), (124, 898), (108, 32658), (108, 31634), (124, 29570), (124, 25474), (124, 17282), (61, 962), (317, 194), (573, 194), (1085, 962), (2109, 962)]
private def lf_1 : List (Nat × Nat) := [(4157, 962), (24637, 962), (16445, 962), (15445, 938), (44, 963), (60, 963), (316, 195), (572, 195), (1084, 963), (2108, 963), (4156, 963), (24636, 963), (16444, 963), (28700, 963), (12380, 17315), (108, 13203), (108, 13202), (15380, 1003), (108, 16274), (108, 15250), (12, 29683), (76, 29619), (268, 28915), (524, 28915), (1036, 29683), (2060, 29683), (12300, 1011), (8204, 5107), (16396, 13299), (13, 29682), (45, 29650), (269, 28914)]
private def lf_2 : List (Nat × Nat) := [(525, 28914), (1037, 29682), (2061, 29682), (12301, 1010), (8205, 5106), (16397, 13298), (44, 29651), (3124, 907), (300, 28883), (556, 28883), (1068, 29651), (2092, 29651), (7220, 907), (27700, 907), (16428, 13267), (77, 29618), (77, 32690), (77, 31666), (3125, 906), (3189, 906), (301, 28882), (557, 28882), (1069, 29650), (2093, 29650), (7221, 906), (11381, 906), (16429, 13266), (12364, 947), (8268, 5043), (28685, 1010), (24589, 5106), (11316, 907)]
private def lf_3 : List (Nat × Nat) := [(11317, 906), (124, 3971), (124, 3970), (3076, 29691), (12380, 4003), (28700, 4035), (12380, 20387), (108, 3987), (108, 3986), (28, 32739), (92, 32675), (284, 31971), (540, 31971), (8284, 8099), (16412, 16355), (108, 8083), (108, 8082), (4124, 28643), (4188, 28579), (4380, 27875), (4636, 27875), (20508, 12227), (124, 2947), (124, 2946), (12380, 2979), (28700, 3011), (12380, 19363), (108, 2963), (108, 2962), (28, 31715), (92, 31651), (284, 30947)]
private def lf_4 : List (Nat × Nat) := [(540, 30947), (1052, 31715), (8284, 7075), (16412, 15331), (108, 7059), (108, 7058), (4124, 27619), (4188, 27555), (4380, 26851), (4636, 26851), (5148, 27619), (20508, 11203), (61, 29634), (317, 28866), (573, 28866), (1085, 29634), (2109, 29634), (16445, 13250), (3189, 29578), (12, 29667), (76, 29603), (268, 28899), (524, 28899), (1036, 29667), (2060, 29667), (8268, 5027), (16396, 13283), (77, 29602), (44, 29635), (60, 29635), (316, 28867), (572, 28867)]
private def lf_5 : List (Nat × Nat) := [(1084, 29635), (2108, 29635), (16444, 13251), (3127, 29640), (12364, 945), (28700, 961), (12364, 4017), (12364, 2993), (12380, 17313), (24589, 5090), (61, 25538), (317, 24770), (573, 24770), (1085, 25538), (2109, 25538), (4157, 25538), (16445, 9154), (3189, 25482), (12, 25571), (76, 25507), (268, 24803), (524, 24803), (1036, 25571), (2060, 25571), (16396, 9155), (77, 25506), (44, 25539), (60, 25539), (316, 24771), (572, 24771), (1084, 25539), (2108, 25539)]
private def lf_6 : List (Nat × Nat) := [(4156, 25539), (16444, 9155), (24636, 961), (3127, 25544), (8268, 5041), (8268, 8113), (8268, 7089), (8268, 5025), (12382, 929), (28703, 992), (3188, 907), (3188, 906), (12, 995), (268, 227), (524, 227), (1036, 995), (2060, 995), (3188, 29578), (3188, 25482), (3188, 17290), (78, 29617), (28702, 993), (78, 32689), (78, 31665), (78, 29601), (78, 25505), (12382, 17313), (28700, 993), (15, 29680), (14, 29681), (12, 29681), (1036, 29681)]
private def lf_7 : List (Nat × Nat) := [(2060, 29681), (28684, 1009), (24588, 5105), (16396, 13297), (7, 32760), (6, 32761), (12374, 4009), (100, 32666), (70, 32697), (260, 28923), (516, 28923), (14422, 1961), (12358, 4025), (8262, 8121), (16454, 8121), (124, 3969), (28700, 4065), (124, 3968), (12382, 20385), (15, 32752), (14, 32753), (12, 32753), (28684, 4081), (24588, 8177), (16396, 16369), (1036, 899), (1036, 898), (1036, 31731), (1036, 17379), (2060, 899), (2060, 898), (2060, 17379)]
private def lf_8 : List (Nat × Nat) := [(31, 32736), (30, 32737), (28, 32737), (94, 32673), (108, 3984), (24604, 8161), (16412, 16353), (4127, 28640), (4126, 28641), (4124, 28641), (4190, 28577), (108, 8080), (20508, 12257), (15, 31728), (14, 31729), (12, 31729), (1036, 31729), (28684, 3057), (24588, 7153), (16396, 15345), (2060, 1923), (2060, 1922), (1028, 31739), (2060, 30707), (2060, 2019), (2060, 30691), (2060, 26595), (2060, 18403), (1031, 31736), (1030, 31737), (1140, 2954), (1124, 31642)]
private def lf_9 : List (Nat × Nat) := [(1094, 31673), (1284, 30971), (1540, 30971), (5220, 2954), (9286, 7097), (17508, 2954), (7, 31736), (6, 31737), (116, 2954), (100, 31642), (70, 31673), (260, 30971), (516, 30971), (4196, 2954), (8262, 7097), (16484, 2954), (2060, 385), (15446, 425), (2060, 29169), (2060, 481), (2060, 384), (2060, 1408), (2060, 29153), (2060, 25057), (2060, 16865), (28700, 3043), (12382, 19361), (31, 31712), (30, 31713), (94, 31649), (540, 31203), (24604, 7139)]
private def lf_10 : List (Nat × Nat) := [(4127, 27616), (4126, 27617), (4190, 27553), (4636, 27107), (20508, 11235), (2052, 29691), (15, 29664), (14, 29665), (12, 29665), (1036, 29665), (2060, 29665), (24588, 5089), (16396, 13281), (15, 25568), (14, 25569), (12, 25569), (1036, 25569), (2060, 25569), (16396, 9185), (108, 29584), (108, 32656), (108, 31632), (124, 29568), (124, 25472), (124, 17280), (15, 992), (14, 993), (12, 993), (1036, 993), (2060, 993), (62, 961), (44, 961)]
private def lf_11 : List (Nat × Nat) := [(60, 961), (3380, 203), (3636, 203), (1084, 961), (2108, 961), (4156, 961), (16444, 961), (3125, 970), (3381, 202), (3637, 202), (7221, 970), (27701, 970), (19509, 970), (12381, 930), (45, 32722), (45, 31698), (61, 17346), (126, 897), (47, 29648), (63, 960), (63, 896), (47, 32720), (47, 31696), (63, 29632), (63, 25536), (63, 17344)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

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

private def g_s1 : Graph := extend g_0 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 3 (extend g_s1 14 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 7 (extend g_s2 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 20 (extend g_s2 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 23 (extend g_s2 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 26 (extend g_s2 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 34 (extend g_s2 1 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 899) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 5 7 _ sub' cert_2
  · exact good_sound (a := 12380) (b := 931) sub' (by decide)
  · exact good_sound (a := 28700) (b := 963) sub' (by decide)
  · exact good_sound (a := 124) (b := 898) sub' (by decide)
  · exact good_sound (a := 124) (b := 898) sub' (by decide)
  · exact good_sound (a := 124) (b := 898) sub' (by decide)
  · exact sound deg 3 20 _ sub' cert_3
  · exact sound deg 3 23 _ sub' cert_4
  · exact sound deg 4 26 _ sub' cert_5
  · exact sound deg 5 34 _ sub' cert_6
  · exact good_sound (a := 12380) (b := 17315) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 41 (extend g_s1 14 7) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact sound deg 4 3 _ sub' cert_1
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 41 _ sub' cert_7
  · exact good_sound (a := 32020) (b := 235) sub' (by decide)
  · exact good_sound (a := 32276) (b := 235) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact absurd rfl hne

private def g_s3 : Graph := extend g_0 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_s3 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 46 (extend g_s3 14 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 52 (extend g_s4 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 53 (extend g_s4 9 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 11

private def g_s6 : Graph := extend g_s5 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 62 (extend g_s6 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 63 (extend g_s6 1 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2060) (b := 899) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2060) (b := 29683) sub' (by decide)
  · exact good_sound (a := 2060) (b := 995) sub' (by decide)
  · exact good_sound (a := 2060) (b := 995) sub' (by decide)
  · exact good_sound (a := 2060) (b := 898) sub' (by decide)
  · exact good_sound (a := 2060) (b := 898) sub' (by decide)
  · exact good_sound (a := 2060) (b := 898) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_12
  · exact sound deg 6 63 _ sub' cert_13
  · exact good_sound (a := 2060) (b := 29667) sub' (by decide)
  · exact good_sound (a := 2060) (b := 25571) sub' (by decide)
  · exact good_sound (a := 2060) (b := 17379) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 31728) sub' (by decide)
  · exact good_sound (a := 14) (b := 31729) sub' (by decide)
  · exact good_sound (a := 12) (b := 31729) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 78) (b := 31665) sub' (by decide)
  · exact good_sound (a := 3188) (b := 906) sub' (by decide)
  · exact good_sound (a := 3188) (b := 906) sub' (by decide)
  · exact good_sound (a := 3188) (b := 906) sub' (by decide)
  · exact good_sound (a := 1036) (b := 31729) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 28684) (b := 3057) sub' (by decide)
  · exact good_sound (a := 24588) (b := 7153) sub' (by decide)
  · exact good_sound (a := 16396) (b := 15345) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 79 (extend g_s4 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 80 (extend g_s4 9 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15446) (b := 937) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_10
  · exact good_sound (a := 28700) (b := 993) sub' (by decide)
  · exact good_sound (a := 28700) (b := 993) sub' (by decide)
  · exact good_sound (a := 124) (b := 896) sub' (by decide)
  · exact good_sound (a := 124) (b := 896) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 53 _ sub' cert_11
  · exact node_5 deg sub'
  · exact sound deg 2 79 _ sub' cert_14
  · exact sound deg 2 80 _ sub' cert_15
  · exact good_sound (a := 12382) (b := 17313) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 81 (extend g_s3 14 7) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 45 _ sub' cert_8
  · exact sound deg 4 46 _ sub' cert_9
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 81 _ sub' cert_16
  · exact good_sound (a := 32020) (b := 235) sub' (by decide)
  · exact good_sound (a := 32276) (b := 235) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact good_sound (a := 31764) (b := 1003) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 86 (extend g_0 6 7) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 86 _ sub' cert_17
  · exact good_sound (a := 15700) (b := 171) sub' (by decide)
  · exact good_sound (a := 15956) (b := 171) sub' (by decide)
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact good_sound (a := 15444) (b := 939) sub' (by decide)
  · exact good_sound (a := 31828) (b := 939) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30198

theorem PEqualNP.Outside.L_lib_30198 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 13], [6, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30198.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
