import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29764

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 108, 1, 109, 2, 110, 111, 112, 3, 113, 107, 110, 110, 0]), (1, [114, 0, 0, 0, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]), (11, [126, 127, 127, 127, 0, 0, 128, 129, 130, 127, 131, 0, 132, 133, 134]), (2, [135, 4, 0, 0, 50, 136, 137, 138, 139, 140, 0, 141, 106, 142, 143]), (8, [144, 5, 0, 145, 146, 144, 144, 144, 0, 0, 147, 148, 144, 144, 144]), (9, [149, 0, 0, 150, 151, 152, 153, 154, 155, 0, 156, 157, 6, 158, 159]), (10, [160, 7, 161, 0, 0, 162, 163, 164, 165, 161, 0, 166, 49, 167, 168]), (7, [169, 0, 8, 170, 171, 169, 169, 0, 0, 16, 172, 173, 169, 169, 169]), (5, [0, 174, 9, 175, 176, 0, 0, 12, 177, 174, 178, 179, 180, 181, 182]), (1, [183, 0, 0, 0, 184, 10, 185, 186, 187, 120, 188, 11, 189, 190, 125]), (11, [191, 192, 193, 192, 0, 0, 194, 195, 196, 192, 197, 0, 198, 199, 134]), (3, [200, 201, 202, 0, 0, 203, 204, 205, 206, 201, 207, 0, 208, 209, 210]), (0, [0, 0, 211, 212, 213, 214, 214, 0, 215, 13, 216, 217, 214, 214, 214]), (1, [218, 0, 0, 0, 219, 14, 220, 221, 187, 120, 188, 15, 222, 223, 125]), (11, [224, 192, 193, 192, 0, 0, 225, 226, 196, 192, 197, 0, 227, 228, 134]), (3, [229, 201, 202, 0, 0, 230, 231, 232, 206, 201, 207, 0, 233, 234, 210]), (13, [0, 17, 235, 236, 237, 238, 238, 239, 240, 33, 241, 242, 238, 0, 0]), (0, [0, 0, 18, 212, 213, 214, 214, 0, 22, 29, 216, 217, 214, 214, 214]), (5, [0, 174, 19, 175, 176, 0, 0, 211, 243, 174, 178, 179, 180, 244, 182]), (1, [183, 0, 0, 0, 184, 20, 185, 245, 246, 120, 188, 21, 189, 247, 125]), (11, [191, 192, 193, 192, 0, 0, 194, 248, 249, 192, 197, 0, 198, 250, 134]), (3, [200, 201, 202, 0, 0, 203, 204, 251, 252, 201, 207, 0, 208, 253, 210]), (5, [0, 174, 23, 175, 176, 0, 0, 215, 26, 174, 178, 179, 180, 244, 182]), (1, [183, 0, 0, 0, 184, 24, 185, 254, 255, 120, 188, 25, 189, 247, 125]), (11, [191, 192, 193, 192, 0, 0, 194, 256, 257, 192, 197, 0, 198, 250, 134]), (3, [200, 201, 202, 0, 0, 203, 204, 258, 259, 201, 207, 0, 208, 253, 210]), (1, [260, 0, 0, 0, 261, 27, 262, 254, 263, 120, 188, 28, 264, 247, 125]), (11, [265, 192, 193, 192, 0, 0, 266, 256, 267, 192, 197, 0, 268, 250, 134]), (3, [269, 201, 202, 0, 0, 270, 271, 258, 272, 201, 207, 0, 273, 253, 210]), (1, [30, 0, 0, 0, 219, 31, 274, 221, 275, 120, 188, 32, 222, 247, 125]), (5, [0, 174, 183, 276, 277, 0, 0, 218, 260, 174, 278, 279, 280, 244, 182]), (11, [281, 192, 193, 192, 0, 0, 282, 226, 267, 192, 197, 0, 227, 250, 134])]
private def br_1 : List (Nat × List Nat) := [(3, [283, 201, 202, 0, 0, 230, 284, 232, 272, 201, 207, 0, 233, 253, 210]), (0, [0, 0, 34, 212, 213, 214, 214, 0, 38, 45, 216, 217, 214, 214, 214]), (5, [0, 174, 35, 175, 176, 0, 0, 211, 243, 174, 178, 179, 180, 244, 182]), (1, [183, 0, 0, 0, 184, 36, 185, 245, 246, 120, 188, 37, 189, 247, 125]), (11, [191, 192, 193, 192, 0, 0, 194, 248, 249, 192, 197, 0, 198, 250, 134]), (3, [200, 201, 202, 0, 0, 203, 204, 251, 252, 201, 207, 0, 208, 253, 210]), (5, [0, 174, 39, 175, 176, 0, 0, 215, 42, 174, 178, 179, 180, 244, 182]), (1, [183, 0, 0, 0, 184, 40, 185, 254, 255, 120, 188, 41, 189, 247, 125]), (11, [191, 192, 193, 192, 0, 0, 194, 256, 257, 192, 197, 0, 198, 250, 134]), (3, [200, 201, 202, 0, 0, 203, 204, 258, 259, 201, 207, 0, 208, 253, 210]), (1, [260, 0, 0, 0, 261, 43, 262, 254, 263, 120, 188, 44, 264, 247, 125]), (11, [265, 192, 193, 192, 0, 0, 266, 256, 267, 192, 197, 0, 268, 250, 134]), (3, [269, 201, 202, 0, 0, 270, 271, 258, 272, 201, 207, 0, 273, 253, 210]), (1, [46, 0, 0, 0, 219, 47, 274, 221, 275, 120, 188, 48, 222, 247, 125]), (5, [0, 174, 183, 276, 277, 0, 0, 218, 260, 174, 278, 279, 280, 244, 182]), (11, [281, 192, 193, 192, 0, 0, 282, 226, 267, 192, 197, 0, 227, 250, 134]), (3, [283, 201, 202, 0, 0, 230, 284, 232, 272, 201, 207, 0, 233, 253, 210]), (4, [285, 286, 287, 286, 0, 0, 288, 289, 290, 286, 287, 291, 0, 292, 293]), (9, [149, 0, 0, 294, 51, 152, 153, 154, 155, 0, 295, 296, 52, 158, 159]), (10, [160, 297, 298, 0, 0, 162, 299, 164, 165, 298, 0, 166, 297, 300, 301]), (4, [302, 53, 303, 98, 0, 0, 304, 305, 306, 303, 307, 102, 0, 308, 309]), (8, [310, 54, 0, 311, 97, 310, 310, 310, 0, 0, 312, 313, 310, 310, 310]), (10, [286, 55, 286, 0, 0, 286, 286, 286, 286, 161, 0, 314, 286, 286, 286]), (7, [315, 0, 56, 316, 317, 315, 315, 0, 0, 64, 318, 319, 315, 315, 315]), (5, [0, 174, 57, 320, 321, 0, 0, 60, 177, 174, 322, 323, 324, 181, 182]), (11, [191, 192, 58, 192, 0, 0, 194, 195, 196, 192, 325, 0, 326, 199, 134]), (1, [183, 0, 0, 0, 327, 193, 185, 186, 187, 120, 188, 59, 193, 190, 125]), (3, [200, 201, 328, 0, 0, 328, 204, 205, 206, 201, 329, 0, 328, 209, 210]), (0, [0, 0, 211, 330, 331, 332, 332, 0, 215, 61, 333, 334, 332, 332, 332]), (11, [224, 192, 62, 192, 0, 0, 225, 335, 196, 192, 325, 0, 336, 228, 134]), (1, [218, 0, 0, 0, 327, 193, 220, 193, 187, 120, 188, 63, 193, 223, 125]), (3, [229, 201, 328, 0, 0, 328, 231, 328, 206, 201, 329, 0, 328, 234, 210])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 65, 235, 337, 338, 339, 339, 239, 240, 81, 340, 341, 339, 0, 0]), (0, [0, 0, 66, 330, 331, 332, 332, 0, 70, 77, 333, 334, 332, 332, 332]), (5, [0, 174, 67, 320, 321, 0, 0, 211, 243, 174, 322, 323, 324, 244, 182]), (11, [191, 192, 68, 192, 0, 0, 194, 248, 249, 192, 325, 0, 326, 250, 134]), (1, [183, 0, 0, 0, 327, 193, 185, 245, 246, 120, 188, 69, 193, 247, 125]), (3, [200, 201, 328, 0, 0, 328, 204, 251, 252, 201, 329, 0, 328, 253, 210]), (5, [0, 174, 71, 320, 321, 0, 0, 215, 74, 174, 322, 323, 324, 244, 182]), (11, [191, 192, 72, 192, 0, 0, 194, 256, 257, 192, 325, 0, 326, 250, 134]), (1, [183, 0, 0, 0, 327, 193, 185, 254, 255, 120, 188, 73, 193, 247, 125]), (3, [200, 201, 328, 0, 0, 328, 204, 258, 259, 201, 329, 0, 328, 253, 210]), (11, [265, 192, 75, 192, 0, 0, 266, 256, 342, 192, 325, 0, 343, 250, 134]), (1, [260, 0, 0, 0, 327, 193, 262, 254, 193, 120, 188, 76, 193, 247, 125]), (3, [269, 201, 328, 0, 0, 328, 271, 258, 328, 201, 329, 0, 328, 253, 210]), (11, [78, 192, 79, 192, 0, 0, 282, 335, 344, 192, 325, 0, 336, 250, 134]), (5, [0, 174, 191, 320, 321, 0, 0, 224, 265, 174, 322, 323, 324, 244, 182]), (1, [193, 0, 0, 0, 327, 193, 274, 193, 193, 120, 188, 80, 193, 247, 125]), (3, [328, 201, 328, 0, 0, 328, 284, 328, 328, 201, 329, 0, 328, 253, 210]), (0, [0, 0, 82, 330, 331, 332, 332, 0, 86, 93, 333, 334, 332, 332, 332]), (5, [0, 174, 83, 320, 321, 0, 0, 211, 243, 174, 322, 323, 324, 244, 182]), (11, [191, 192, 84, 192, 0, 0, 194, 248, 249, 192, 325, 0, 326, 250, 134]), (1, [183, 0, 0, 0, 327, 193, 185, 245, 246, 120, 188, 85, 193, 247, 125]), (3, [200, 201, 328, 0, 0, 328, 204, 251, 252, 201, 329, 0, 328, 253, 210]), (5, [0, 174, 87, 320, 321, 0, 0, 215, 90, 174, 322, 323, 324, 244, 182]), (11, [191, 192, 88, 192, 0, 0, 194, 256, 257, 192, 325, 0, 326, 250, 134]), (1, [183, 0, 0, 0, 327, 193, 185, 254, 255, 120, 188, 89, 193, 247, 125]), (3, [200, 201, 328, 0, 0, 328, 204, 258, 259, 201, 329, 0, 328, 253, 210]), (11, [265, 192, 91, 192, 0, 0, 266, 256, 342, 192, 325, 0, 343, 250, 134]), (1, [260, 0, 0, 0, 327, 193, 262, 254, 193, 120, 188, 92, 193, 247, 125]), (3, [269, 201, 328, 0, 0, 328, 271, 258, 328, 201, 329, 0, 328, 253, 210]), (11, [94, 192, 95, 192, 0, 0, 282, 335, 344, 192, 325, 0, 336, 250, 134]), (5, [0, 174, 191, 320, 321, 0, 0, 224, 265, 174, 322, 323, 324, 244, 182]), (1, [193, 0, 0, 0, 327, 193, 274, 193, 193, 120, 188, 96, 193, 247, 125])]
private def br_3 : List (Nat × List Nat) := [(3, [328, 201, 328, 0, 0, 328, 284, 328, 328, 201, 329, 0, 328, 253, 210]), (10, [286, 345, 345, 0, 0, 286, 346, 286, 286, 345, 0, 314, 286, 347, 348]), (1, [349, 0, 0, 0, 115, 349, 117, 349, 99, 120, 121, 350, 349, 124, 125]), (7, [351, 0, 187, 352, 352, 351, 351, 0, 0, 100, 353, 352, 351, 351, 351]), (8, [354, 355, 0, 101, 356, 354, 354, 354, 0, 0, 357, 358, 354, 354, 354]), (10, [286, 359, 359, 0, 0, 286, 360, 286, 286, 359, 0, 314, 286, 361, 362]), (10, [291, 103, 291, 0, 0, 291, 291, 291, 291, 298, 0, 166, 291, 291, 291]), (1, [363, 0, 0, 0, 115, 363, 117, 363, 104, 120, 188, 105, 363, 124, 125]), (8, [364, 365, 0, 359, 366, 364, 364, 364, 0, 0, 367, 366, 364, 364, 364]), (3, [328, 368, 328, 0, 0, 328, 369, 328, 328, 368, 370, 0, 328, 371, 372]), (4, [285, 373, 307, 373, 0, 0, 374, 289, 290, 373, 375, 376, 0, 377, 378]), (3, [379, 368, 380, 0, 0, 381, 382, 383, 384, 368, 385, 0, 386, 387, 210])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2603, 29780), (2607, 28752), (575, 28736), (2603, 30164), (2603, 30036), (2607, 29776), (515, 30840), (2989, 28754), (547, 30808), (25154, 7613), (642, 30840), (770, 30840), (514, 32253), (2989, 29778), (2595, 28760), (957, 28738), (25090, 7677), (16898, 15869), (2575, 28768), (2574, 28768), (27210, 5557), (2702, 28768), (2830, 28768), (3598, 28768), (1973, 30794), (27146, 5621), (18954, 13813), (901, 30842), (933, 30810), (25156, 6331), (900, 30843), (772, 30971)]
private def lf_1 : List (Nat × Nat) := [(516, 30971), (2981, 28762), (25092, 6395), (16900, 14587), (518, 29153), (518, 31225), (518, 29169), (518, 32249), (518, 31217), (897, 31870), (953, 28742), (945, 28742), (929, 31838), (25152, 7615), (896, 31871), (768, 31999), (1977, 28742), (2993, 28742), (25088, 7679), (16896, 15871), (1925, 30842), (1540, 31227), (1957, 30810), (26180, 6587), (1924, 30843), (1796, 30971), (4005, 28762), (26116, 6651), (17924, 14843), (518, 28897), (518, 30969), (518, 28913)]
private def lf_2 : List (Nat × Nat) := [(518, 31993), (518, 30961), (2602, 30165), (518, 6200), (518, 4144), (2858, 29909), (518, 7224), (518, 6192), (518, 4128), (27178, 5589), (18986, 13781), (515, 7228), (2604, 29139), (579, 7228), (642, 7228), (770, 31997), (1538, 31229), (572, 29123), (8707, 7228), (2571, 5172), (2570, 30197), (2572, 29155), (2635, 5172), (2698, 5172), (2826, 29941), (3596, 29155), (1588, 31179), (10763, 5172), (523, 5172), (522, 30197), (524, 31219), (556, 31187)]
private def lf_3 : List (Nat × Nat) := [(587, 5172), (650, 5172), (778, 29941), (1548, 31219), (1588, 29131), (8715, 5172), (16906, 13813), (2730, 29781), (518, 30841), (518, 28785), (518, 28769), (2730, 30037), (518, 31865), (518, 30833), (515, 7612), (2605, 28754), (579, 7612), (573, 29122), (573, 28738), (8707, 7612), (2571, 5556), (2635, 5556), (2700, 28771), (1589, 30794), (10763, 5556), (523, 5556), (557, 30802), (587, 5556), (652, 30835), (1589, 28746), (8715, 5556), (2603, 13396)]
private def lf_4 : List (Nat × Nat) := [(518, 14456), (518, 12400), (518, 12384), (2603, 13780), (2603, 13652), (518, 15480), (518, 14448), (2858, 29781), (10794, 5589), (642, 31869), (770, 31869), (8706, 7677), (2698, 29813), (2826, 29813), (10762, 5621), (650, 29813), (778, 29813), (8714, 5621), (642, 32125), (770, 7228), (2698, 30069), (2826, 5172), (650, 30069), (778, 5172), (515, 7484), (2860, 28883), (579, 7484), (701, 28994), (828, 28867), (2571, 5428), (2635, 5428), (2828, 28899)]
private def lf_5 : List (Nat × Nat) := [(1844, 30923), (523, 5428), (812, 30931), (587, 5428), (780, 30963), (1844, 28875), (8770, 7613), (573, 28994), (515, 6200), (515, 4144), (515, 7224), (515, 6192), (515, 4128), (2573, 28770), (10826, 5557), (525, 30834), (8778, 5557), (1941, 30826), (538, 30181), (1556, 31211), (25178, 5541), (1940, 30827), (1812, 30955), (2586, 30181), (25114, 5605), (16922, 13797), (2985, 29782), (4009, 28758), (2977, 29790), (945, 29766), (1540, 30971), (26180, 6331)]
private def lf_6 : List (Nat × Nat) := [(26116, 6395), (17924, 14587), (917, 30826), (532, 30955), (25172, 6315), (916, 30827), (788, 30955), (1556, 30955), (25108, 6379), (16916, 14571), (534, 29153), (534, 31209), (534, 32233), (534, 31201), (538, 32229), (534, 28897), (534, 30953), (1542, 28913), (534, 31977), (534, 30945), (534, 6184), (1542, 4144), (534, 7208), (534, 6176), (534, 4128), (3594, 29173), (564, 31179), (530, 32237), (2578, 30189), (1546, 29173), (534, 30825), (1542, 28785)]
private def lf_7 : List (Nat × Nat) := [(534, 28769), (534, 31849), (534, 30817), (565, 31178), (565, 30794), (534, 14440), (1542, 12400), (534, 12384), (534, 15464), (534, 14432), (693, 31050), (820, 30923), (565, 31050), (1542, 29169), (26182, 4529), (26118, 4593), (17926, 12785), (540, 28899), (540, 30947), (770, 28897), (770, 30969), (770, 31993), (542, 29153), (540, 29155), (2733, 29010), (2733, 30034), (542, 31201), (1542, 31225), (26182, 6585), (26118, 6649), (17926, 14841), (2588, 28899)]
private def lf_8 : List (Nat × Nat) := [(1542, 29153), (2588, 29155), (1542, 31217), (2588, 30179), (522, 32245), (25162, 7605), (1546, 31221), (25098, 7669), (16906, 15861), (538, 29157), (25178, 4517), (1562, 29157), (2586, 29157), (25114, 4581), (16922, 12773), (527, 30832), (526, 30832), (559, 30800), (25162, 5557), (654, 30832), (782, 30832), (1550, 30832), (1973, 28746), (25098, 5621)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 108 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 108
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 14 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 9

private def g_s2 : Graph := extend g_s1 2 1

private def g_s3 : Graph := extend g_s2 8 1

private def g_s4 : Graph := extend g_s3 9 12

private def g_s5 : Graph := extend g_s4 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 8 (extend g_s5 7 2) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 17 (extend g_s6 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 33 (extend g_s6 13 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 17 _ sub' cert_3
  · exact good_sound (a := 2603) (b := 13396) sub' (by decide)
  · exact good_sound (a := 518) (b := 14456) sub' (by decide)
  · exact good_sound (a := 518) (b := 12400) sub' (by decide)
  · exact good_sound (a := 518) (b := 12384) sub' (by decide)
  · exact good_sound (a := 518) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13780) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13652) sub' (by decide)
  · exact sound deg 5 33 _ sub' cert_4
  · exact good_sound (a := 518) (b := 15480) sub' (by decide)
  · exact good_sound (a := 518) (b := 14448) sub' (by decide)
  · exact good_sound (a := 518) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 8 _ sub' cert_2
  · exact good_sound (a := 518) (b := 30969) sub' (by decide)
  · exact good_sound (a := 518) (b := 28913) sub' (by decide)
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 518) (b := 31993) sub' (by decide)
  · exact good_sound (a := 518) (b := 30961) sub' (by decide)
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)
  · exact good_sound (a := 518) (b := 28897) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 49 (extend g_s4 10 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1925) (b := 30842) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1540) (b := 31227) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1957) (b := 30810) sub' (by decide)
  · exact good_sound (a := 26180) (b := 6587) sub' (by decide)
  · exact good_sound (a := 1924) (b := 30843) sub' (by decide)
  · exact good_sound (a := 1796) (b := 30971) sub' (by decide)
  · exact good_sound (a := 1540) (b := 31227) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4005) (b := 28762) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_5
  · exact good_sound (a := 26116) (b := 6651) sub' (by decide)
  · exact good_sound (a := 17924) (b := 14843) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 953) (b := 28742) sub' (by decide)
  · exact good_sound (a := 945) (b := 28742) sub' (by decide)
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact good_sound (a := 25152) (b := 7615) sub' (by decide)
  · exact good_sound (a := 896) (b := 31871) sub' (by decide)
  · exact good_sound (a := 768) (b := 31999) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1977) (b := 28742) sub' (by decide)
  · exact good_sound (a := 2993) (b := 28742) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 25088) (b := 7679) sub' (by decide)
  · exact good_sound (a := 16896) (b := 15871) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 518) (b := 31225) sub' (by decide)
  · exact good_sound (a := 518) (b := 29169) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 518) (b := 32249) sub' (by decide)
  · exact good_sound (a := 518) (b := 31217) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)
  · exact good_sound (a := 518) (b := 29153) sub' (by decide)

private def g_s7 : Graph := extend g_s1 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 51 (extend g_s7 9 4) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 9 12

private def g_s9 : Graph := extend g_s8 4 1

private def g_s10 : Graph := extend g_s9 8 1

private def g_s11 : Graph := extend g_s10 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 56 (extend g_s11 7 2) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 65 (extend g_s12 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 81 (extend g_s12 13 9) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 65 _ sub' cert_8
  · exact good_sound (a := 2603) (b := 13396) sub' (by decide)
  · exact good_sound (a := 534) (b := 14440) sub' (by decide)
  · exact good_sound (a := 1542) (b := 12400) sub' (by decide)
  · exact good_sound (a := 534) (b := 12384) sub' (by decide)
  · exact good_sound (a := 534) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13780) sub' (by decide)
  · exact good_sound (a := 2603) (b := 13652) sub' (by decide)
  · exact sound deg 6 81 _ sub' cert_9
  · exact good_sound (a := 534) (b := 15464) sub' (by decide)
  · exact good_sound (a := 534) (b := 14432) sub' (by decide)
  · exact good_sound (a := 534) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 56 _ sub' cert_7
  · exact good_sound (a := 534) (b := 30953) sub' (by decide)
  · exact good_sound (a := 1542) (b := 28913) sub' (by decide)
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 534) (b := 31977) sub' (by decide)
  · exact good_sound (a := 534) (b := 30945) sub' (by decide)
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)
  · exact good_sound (a := 534) (b := 28897) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 1540) (b := 31227) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 538) (b := 32229) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)
  · exact good_sound (a := 538) (b := 30181) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 97 (extend g_s9 8 4) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 534) (b := 31209) sub' (by decide)
  · exact sound deg 2 97 _ sub' cert_10
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 534) (b := 32233) sub' (by decide)
  · exact good_sound (a := 534) (b := 31201) sub' (by decide)
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)
  · exact good_sound (a := 534) (b := 29153) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 98 (extend g_s8 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 102 (extend g_s8 4 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 917) (b := 30826) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 532) (b := 30955) sub' (by decide)
  · exact sound deg 5 98 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 25172) (b := 6315) sub' (by decide)
  · exact good_sound (a := 916) (b := 30827) sub' (by decide)
  · exact good_sound (a := 788) (b := 30955) sub' (by decide)
  · exact good_sound (a := 532) (b := 30955) sub' (by decide)
  · exact good_sound (a := 1556) (b := 30955) sub' (by decide)
  · exact sound deg 4 102 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact good_sound (a := 25108) (b := 6379) sub' (by decide)
  · exact good_sound (a := 16916) (b := 14571) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 29782) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_6
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact good_sound (a := 25152) (b := 7615) sub' (by decide)
  · exact good_sound (a := 896) (b := 31871) sub' (by decide)
  · exact good_sound (a := 768) (b := 31999) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4009) (b := 28758) sub' (by decide)
  · exact good_sound (a := 2977) (b := 29790) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 25088) (b := 7679) sub' (by decide)
  · exact good_sound (a := 16896) (b := 15871) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 106 (extend g_s1 2 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 901) (b := 30842) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 933) (b := 30810) sub' (by decide)
  · exact good_sound (a := 25156) (b := 6331) sub' (by decide)
  · exact good_sound (a := 900) (b := 30843) sub' (by decide)
  · exact good_sound (a := 772) (b := 30971) sub' (by decide)
  · exact good_sound (a := 516) (b := 30971) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2981) (b := 28762) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_13
  · exact good_sound (a := 25092) (b := 6395) sub' (by decide)
  · exact good_sound (a := 16900) (b := 14587) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 107 (extend g_0 14 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2603) (b := 29780) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 2607) (b := 28752) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 575) (b := 28736) sub' (by decide)
  · exact good_sound (a := 2603) (b := 30164) sub' (by decide)
  · exact good_sound (a := 2603) (b := 30036) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2607) (b := 29776) sub' (by decide)
  · exact sound deg 2 107 _ sub' cert_14
  · exact good_sound (a := 575) (b := 28736) sub' (by decide)
  · exact good_sound (a := 575) (b := 28736) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29764

theorem PEqualNP.Outside.L_lib_29764 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29764.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
