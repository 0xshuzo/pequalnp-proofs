import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29770

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [5, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 14 ∧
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
  a.testBit 9 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 103, 1, 104, 2, 0, 105, 106, 3, 107, 108, 102, 109, 110]), (1, [111, 0, 0, 0, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122]), (12, [123, 124, 124, 124, 0, 0, 125, 126, 127, 124, 128, 129, 0, 130, 131]), (13, [132, 4, 133, 70, 133, 0, 134, 135, 136, 133, 133, 133, 75, 0, 0]), (11, [137, 5, 137, 0, 0, 137, 137, 137, 137, 138, 137, 0, 139, 69, 137]), (8, [140, 6, 0, 141, 142, 140, 140, 140, 0, 0, 67, 68, 143, 144, 140]), (9, [145, 0, 0, 146, 147, 148, 149, 150, 151, 0, 7, 8, 152, 153, 9]), (2, [154, 155, 0, 0, 156, 154, 154, 154, 154, 157, 0, 158, 159, 160, 154]), (10, [161, 162, 161, 0, 163, 161, 161, 161, 161, 164, 0, 0, 165, 166, 161]), (14, [167, 10, 168, 169, 170, 0, 0, 171, 172, 13, 173, 174, 175, 176, 0]), (1, [177, 0, 0, 0, 178, 11, 114, 179, 180, 117, 181, 182, 12, 183, 184]), (12, [185, 186, 187, 186, 0, 0, 125, 188, 189, 186, 190, 191, 0, 192, 193]), (3, [194, 195, 194, 0, 0, 194, 196, 194, 194, 195, 194, 194, 0, 197, 194]), (10, [161, 14, 161, 0, 40, 161, 161, 161, 161, 164, 0, 0, 165, 66, 161]), (7, [198, 0, 15, 199, 200, 198, 198, 0, 0, 24, 39, 201, 202, 203, 198]), (5, [0, 204, 16, 205, 206, 0, 0, 19, 207, 204, 23, 208, 209, 210, 211]), (1, [212, 0, 0, 0, 178, 17, 114, 213, 214, 117, 215, 182, 18, 183, 216]), (12, [217, 186, 187, 186, 0, 0, 125, 218, 219, 186, 190, 191, 0, 192, 220]), (3, [221, 195, 194, 0, 0, 194, 196, 222, 223, 195, 194, 194, 0, 197, 194]), (0, [0, 0, 224, 225, 226, 227, 227, 0, 228, 20, 229, 230, 231, 232, 227]), (1, [233, 0, 0, 0, 178, 21, 114, 234, 214, 117, 215, 182, 22, 183, 235]), (12, [236, 186, 187, 186, 0, 0, 125, 237, 219, 186, 190, 191, 0, 192, 238]), (3, [239, 195, 194, 0, 0, 194, 196, 194, 223, 195, 194, 194, 0, 197, 194]), (1, [240, 0, 0, 0, 178, 241, 114, 242, 214, 117, 215, 182, 243, 183, 244]), (0, [0, 0, 25, 225, 226, 227, 227, 0, 30, 34, 38, 230, 231, 232, 227]), (5, [0, 204, 26, 205, 206, 0, 0, 224, 245, 204, 29, 208, 209, 210, 211]), (1, [212, 0, 0, 0, 178, 27, 114, 246, 247, 117, 215, 182, 28, 183, 216]), (12, [217, 186, 187, 186, 0, 0, 125, 248, 249, 186, 190, 191, 0, 192, 220]), (3, [221, 195, 194, 0, 0, 194, 196, 250, 251, 195, 194, 194, 0, 197, 194]), (1, [240, 0, 0, 0, 178, 241, 114, 246, 247, 117, 215, 182, 243, 183, 235]), (1, [31, 0, 0, 0, 178, 32, 114, 252, 253, 117, 215, 182, 33, 183, 254]), (5, [0, 204, 212, 255, 256, 0, 0, 233, 257, 204, 240, 258, 259, 260, 261])]
private def br_1 : List (Nat × List Nat) := [(12, [262, 186, 187, 186, 0, 0, 125, 263, 189, 186, 190, 191, 0, 192, 264]), (3, [194, 195, 194, 0, 0, 194, 196, 265, 194, 195, 194, 194, 0, 197, 194]), (1, [35, 0, 0, 0, 178, 36, 114, 234, 266, 117, 215, 182, 37, 183, 235]), (5, [0, 204, 212, 255, 256, 0, 0, 233, 257, 204, 240, 258, 259, 260, 261]), (12, [267, 186, 187, 186, 0, 0, 125, 237, 189, 186, 190, 191, 0, 192, 238]), (3, [194, 195, 194, 0, 0, 194, 196, 194, 194, 195, 194, 194, 0, 197, 194]), (2, [154, 268, 0, 0, 269, 154, 270, 271, 272, 273, 0, 274, 159, 275, 154]), (2, [154, 276, 0, 0, 277, 154, 278, 154, 279, 273, 0, 280, 159, 281, 154]), (7, [282, 0, 41, 283, 284, 282, 282, 0, 0, 50, 65, 285, 286, 287, 282]), (5, [0, 204, 42, 288, 289, 0, 0, 45, 207, 204, 49, 290, 291, 292, 293]), (1, [212, 0, 0, 0, 178, 43, 114, 213, 214, 117, 181, 182, 44, 183, 216]), (12, [217, 186, 187, 186, 0, 0, 125, 218, 219, 186, 190, 294, 0, 192, 295]), (3, [221, 195, 194, 0, 0, 194, 196, 222, 223, 195, 194, 296, 0, 197, 194]), (0, [0, 0, 224, 297, 298, 299, 299, 0, 228, 46, 229, 300, 301, 302, 299]), (1, [233, 0, 0, 0, 178, 47, 114, 234, 214, 117, 181, 182, 48, 183, 235]), (12, [236, 186, 187, 186, 0, 0, 125, 237, 219, 186, 190, 294, 0, 192, 303]), (3, [239, 195, 194, 0, 0, 194, 196, 194, 223, 195, 194, 296, 0, 197, 194]), (1, [240, 0, 0, 0, 178, 304, 114, 242, 214, 117, 181, 182, 305, 183, 244]), (0, [0, 0, 51, 297, 306, 299, 299, 0, 56, 60, 64, 307, 301, 308, 299]), (5, [0, 204, 52, 288, 289, 0, 0, 224, 245, 204, 55, 290, 291, 292, 293]), (1, [212, 0, 0, 0, 178, 53, 114, 246, 247, 117, 181, 182, 54, 183, 216]), (12, [217, 186, 187, 186, 0, 0, 125, 248, 249, 186, 190, 294, 0, 192, 295]), (3, [221, 195, 194, 0, 0, 194, 196, 250, 251, 195, 194, 296, 0, 197, 194]), (1, [240, 0, 0, 0, 178, 304, 114, 246, 247, 117, 181, 182, 305, 183, 235]), (1, [57, 0, 0, 0, 178, 58, 114, 252, 253, 117, 181, 182, 59, 183, 254]), (5, [0, 204, 212, 255, 256, 0, 0, 233, 257, 204, 240, 258, 259, 260, 261]), (12, [262, 186, 187, 186, 0, 0, 125, 263, 189, 186, 190, 294, 0, 192, 309]), (3, [194, 195, 194, 0, 0, 194, 196, 265, 194, 195, 194, 296, 0, 197, 194]), (1, [61, 0, 0, 0, 178, 62, 114, 234, 266, 117, 181, 182, 63, 183, 235]), (5, [0, 204, 212, 255, 256, 0, 0, 233, 257, 204, 240, 258, 259, 260, 261]), (12, [267, 186, 187, 186, 0, 0, 125, 237, 189, 186, 190, 294, 0, 192, 303]), (3, [194, 195, 194, 0, 0, 194, 196, 194, 194, 195, 194, 296, 0, 197, 194])]
private def br_2 : List (Nat × List Nat) := [(2, [154, 268, 0, 0, 269, 154, 270, 271, 272, 273, 0, 274, 159, 275, 154]), (2, [154, 276, 0, 0, 277, 154, 278, 154, 279, 273, 0, 280, 159, 281, 154]), (4, [310, 311, 312, 311, 0, 0, 313, 314, 315, 311, 312, 316, 317, 0, 318]), (2, [154, 319, 0, 0, 320, 154, 321, 154, 154, 273, 0, 322, 159, 323, 154]), (10, [161, 324, 324, 0, 325, 161, 326, 161, 161, 324, 0, 0, 165, 327, 161]), (4, [310, 328, 329, 328, 0, 0, 330, 314, 315, 328, 329, 329, 331, 0, 332]), (1, [333, 0, 0, 0, 112, 333, 114, 333, 71, 117, 118, 119, 334, 121, 333]), (7, [335, 0, 214, 336, 336, 335, 335, 0, 0, 72, 337, 338, 336, 336, 335]), (8, [140, 339, 0, 73, 340, 140, 140, 140, 0, 0, 341, 342, 143, 343, 140]), (11, [137, 141, 141, 0, 0, 137, 344, 137, 137, 141, 141, 0, 139, 74, 137]), (4, [345, 346, 346, 328, 0, 0, 347, 348, 315, 346, 346, 346, 331, 0, 349]), (1, [350, 0, 0, 0, 112, 350, 114, 350, 76, 117, 118, 119, 101, 121, 122]), (7, [335, 0, 214, 336, 351, 335, 335, 0, 0, 77, 337, 338, 351, 351, 335]), (5, [0, 204, 352, 353, 354, 0, 0, 78, 86, 204, 355, 356, 354, 354, 357]), (0, [0, 0, 247, 358, 359, 360, 360, 0, 228, 79, 361, 362, 359, 359, 360]), (8, [363, 266, 0, 80, 364, 363, 363, 363, 0, 0, 365, 366, 82, 367, 363]), (11, [368, 141, 141, 0, 0, 369, 344, 369, 369, 141, 141, 0, 370, 81, 369]), (4, [371, 346, 346, 372, 0, 0, 347, 348, 315, 346, 346, 346, 331, 0, 373]), (3, [374, 375, 376, 0, 0, 377, 378, 379, 83, 375, 380, 381, 0, 382, 383]), (9, [384, 0, 0, 385, 386, 387, 149, 388, 151, 0, 389, 390, 391, 392, 84]), (11, [393, 394, 394, 0, 0, 369, 395, 369, 369, 394, 394, 0, 396, 85, 369]), (4, [397, 398, 398, 398, 0, 0, 399, 400, 315, 398, 401, 402, 331, 0, 373]), (0, [0, 0, 247, 358, 359, 360, 360, 0, 87, 94, 361, 362, 359, 359, 360]), (8, [363, 253, 0, 88, 340, 363, 363, 363, 0, 0, 341, 342, 90, 343, 363]), (11, [403, 141, 141, 0, 0, 369, 344, 404, 369, 141, 141, 0, 405, 89, 369]), (4, [406, 346, 346, 372, 0, 0, 347, 407, 315, 346, 346, 346, 331, 0, 408]), (3, [409, 375, 376, 0, 0, 410, 378, 411, 91, 375, 380, 381, 0, 412, 413]), (9, [414, 0, 0, 385, 415, 416, 149, 388, 151, 0, 417, 418, 391, 419, 92]), (11, [420, 394, 394, 0, 0, 369, 395, 421, 369, 394, 394, 0, 405, 93, 369]), (4, [422, 398, 398, 398, 0, 0, 399, 423, 315, 398, 401, 402, 331, 0, 408]), (8, [363, 266, 0, 95, 364, 363, 363, 363, 0, 0, 365, 366, 97, 367, 363]), (11, [403, 141, 141, 0, 0, 369, 344, 424, 369, 141, 141, 0, 370, 96, 369])]
private def br_3 : List (Nat × List Nat) := [(4, [406, 346, 346, 372, 0, 0, 347, 425, 315, 346, 346, 346, 331, 0, 373]), (3, [409, 375, 376, 0, 0, 377, 378, 426, 98, 375, 380, 381, 0, 382, 383]), (9, [427, 0, 0, 385, 386, 387, 149, 388, 151, 0, 389, 390, 391, 392, 99]), (11, [420, 394, 394, 0, 0, 369, 395, 428, 369, 394, 394, 0, 396, 100, 369]), (4, [422, 398, 398, 398, 0, 0, 399, 429, 315, 398, 401, 402, 331, 0, 373]), (3, [194, 375, 194, 0, 0, 194, 430, 194, 194, 375, 194, 194, 0, 431, 194]), (3, [432, 375, 433, 0, 0, 434, 196, 435, 436, 375, 437, 438, 0, 431, 439])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(4651, 27732), (4655, 24656), (4651, 28116), (4651, 27988), (4655, 27728), (4655, 26704), (575, 24640), (575, 16448), (515, 28792), (5037, 24658), (547, 28760), (578, 32189), (642, 28792), (770, 28792), (514, 32253), (5037, 27730), (5037, 26706), (4643, 24664), (957, 24642), (957, 16450), (4623, 16480), (4622, 16480), (4682, 28085), (4750, 16480), (4878, 16480), (5646, 16480), (6670, 16480), (4021, 28746), (4021, 20554), (12181, 20586), (11796, 20715), (11860, 20651)]
private def lf_1 : List (Nat × Nat) := [(12180, 20587), (12052, 20715), (8730, 19941), (3588, 28923), (8730, 24037), (8734, 16865), (3590, 29177), (3590, 25073), (8734, 20961), (3590, 25057), (897, 31870), (953, 19526), (945, 19526), (929, 31838), (576, 32191), (896, 31871), (768, 31999), (5041, 19526), (9121, 19526), (8730, 16869), (1977, 16454), (6057, 24662), (516, 29179), (1977, 18502), (8730, 20965), (1977, 24646), (8730, 17893), (3001, 17478), (7081, 25686), (1540, 29179), (8730, 21989), (3001, 25670)]
private def lf_2 : List (Nat × Nat) := [(4714, 28053), (4651, 27668), (3590, 28696), (4655, 24592), (4651, 28052), (4651, 27924), (4655, 27664), (4655, 26640), (3590, 28688), (575, 24576), (636, 16771), (8722, 24045), (636, 16770), (636, 16642), (3586, 29181), (2562, 30205), (8706, 24061), (636, 16386), (5005, 16482), (4618, 28149), (4620, 16867), (5004, 16483), (4876, 16611), (5644, 16867), (6668, 16867), (12810, 19957), (3700, 20490), (12818, 19949), (522, 28149), (586, 28085), (8714, 19957), (1542, 16609)]
private def lf_3 : List (Nat × Nat) := [(1542, 28921), (1542, 24817), (1542, 30969), (1542, 28913), (1542, 24801), (4650, 28117), (1542, 28728), (1542, 24624), (4906, 27861), (1542, 30776), (1542, 28720), (1542, 24608), (1542, 16416), (515, 31804), (642, 31804), (770, 31997), (1538, 29181), (572, 16835), (4619, 27700), (4746, 27700), (4874, 27893), (3636, 20939), (523, 27700), (650, 27700), (778, 27893), (4778, 27733), (1542, 28793), (1542, 24689), (1542, 16481), (4778, 27989), (4782, 27729), (1542, 30841)]
private def lf_4 : List (Nat × Nat) := [(1542, 28785), (1542, 24673), (515, 32188), (573, 16834), (573, 16450), (4619, 28084), (4748, 16483), (3637, 20554), (523, 28084), (515, 31800), (1570, 29149), (642, 31800), (5666, 25053), (1596, 16835), (4906, 27733), (642, 31869), (770, 31869), (4746, 27765), (4874, 27765), (650, 27765), (778, 27765), (642, 32125), (701, 16706), (701, 16450), (515, 28728), (515, 24624), (515, 32060), (515, 30776), (515, 28720), (515, 24608), (515, 16416), (4749, 16482)]
private def lf_5 : List (Nat × Nat) := [(4746, 28021), (3765, 20554), (650, 28021), (573, 16706), (4621, 16482), (518, 31865), (8726, 23657), (582, 31801), (646, 31865), (774, 31865), (516, 32251), (2566, 29817), (8710, 23673), (518, 31993), (8726, 23785), (582, 31929), (774, 31993), (2566, 29945), (8710, 23801), (8734, 16609), (3590, 28921), (3590, 24817), (9750, 22761), (8734, 20705), (3590, 24801), (3590, 28728), (3590, 24624), (9750, 22568), (8734, 20512), (3590, 24608), (8734, 16416), (6666, 26101)]
private def lf_6 : List (Nat × Nat) := [(1588, 20939), (2570, 26101), (3590, 28793), (4782, 24657), (8734, 16481), (4782, 26705), (8734, 20577), (702, 24641), (1589, 20554), (3618, 29149), (7714, 25053), (3590, 24689), (9750, 22633), (3590, 24673), (1717, 20554), (3989, 20586), (538, 26085), (3604, 20971), (602, 26021), (3988, 20587), (3860, 20715), (2586, 26085), (4634, 26085), (10149, 20570), (518, 32249), (8726, 24041), (582, 32185), (2566, 30201), (8710, 24057), (1542, 31225), (9750, 23017), (1606, 31161)]
private def lf_7 : List (Nat × Nat) := [(9734, 23033), (538, 28133), (3604, 20715), (602, 28069), (4634, 28133), (12197, 20570), (8732, 16611), (8732, 20707), (770, 16609), (770, 28921), (770, 31993), (770, 30969), (8732, 16867), (4781, 24914), (4781, 27986), (4781, 26962), (701, 24898), (3654, 29113), (3733, 20842), (3606, 20969), (3670, 20905), (3732, 20843), (11941, 20826), (12828, 16611), (770, 28913), (770, 31804), (770, 28728), (770, 28720), (770, 31800), (770, 30776), (770, 16416), (770, 28793)]
private def lf_8 : List (Nat × Nat) := [(770, 28785), (770, 16481), (770, 31865), (770, 30841), (12830, 16865), (4653, 24914), (4653, 27986), (4653, 26962), (573, 24898), (3591, 29112), (12826, 19941), (7717, 24922), (3607, 20904), (538, 32229), (11813, 20826), (527, 29104), (522, 32245), (526, 29169), (557, 29010), (590, 29105), (652, 29043), (1550, 29169), (2574, 29169), (3637, 24650), (3637, 16458), (513, 32254), (776, 31991), (561, 19790), (545, 32094), (640, 32127), (3633, 16718), (2609, 17742)]
private def lf_9 : List (Nat × Nat) := [(12816, 19951), (8737, 19790), (3591, 29104), (3590, 29169), (3654, 29105), (7717, 24666), (543, 20896), (542, 20961), (606, 20897), (668, 20835), (1566, 20961), (2590, 20961), (3591, 28984), (3718, 29049), (7972, 24795), (3607, 20776), (3734, 20841), (12068, 20699), (527, 28976), (685, 29010), (654, 29041), (3892, 24779), (3892, 16587), (641, 32126), (689, 19790), (800, 31967), (3761, 16718), (2737, 17742), (8865, 19790), (3591, 28976), (3718, 29041), (543, 20768)]
private def lf_10 : List (Nat × Nat) := [(670, 20833), (3718, 28984), (3734, 20776), (654, 28976), (513, 32126), (3718, 28976), (670, 20768), (586, 32181), (4021, 24650), (527, 28784), (526, 28784), (559, 28752), (654, 28784), (782, 28784), (1550, 28784), (2574, 28784), (4021, 16458)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 103 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 103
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
private theorem cert_0 : check 2 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 9

private def g_s2 : Graph := extend g_s1 13 1

private def g_s3 : Graph := extend g_s2 11 1

private def g_s4 : Graph := extend g_s3 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_s4 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_s4 9 11) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 10 (extend g_s5 14 1) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 14 9

private def g_s7 : Graph := extend g_s6 10 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 15 (extend g_s7 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 24 (extend g_s7 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 39 (extend g_s7 7 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1542) (b := 16609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 15 _ sub' cert_5
  · exact good_sound (a := 1542) (b := 28921) sub' (by decide)
  · exact good_sound (a := 1542) (b := 24817) sub' (by decide)
  · exact good_sound (a := 1542) (b := 16609) sub' (by decide)
  · exact good_sound (a := 1542) (b := 16609) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 24 _ sub' cert_6
  · exact sound deg 2 39 _ sub' cert_7
  · exact good_sound (a := 1542) (b := 30969) sub' (by decide)
  · exact good_sound (a := 1542) (b := 28913) sub' (by decide)
  · exact good_sound (a := 1542) (b := 24801) sub' (by decide)
  · exact good_sound (a := 1542) (b := 16609) sub' (by decide)

private def g_s8 : Graph := extend g_s6 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 41 (extend g_s8 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 50 (extend g_s8 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 65 (extend g_s8 7 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8734) (b := 16609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 41 _ sub' cert_8
  · exact good_sound (a := 3590) (b := 28921) sub' (by decide)
  · exact good_sound (a := 3590) (b := 24817) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16609) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16609) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 50 _ sub' cert_9
  · exact sound deg 2 65 _ sub' cert_10
  · exact good_sound (a := 9750) (b := 22761) sub' (by decide)
  · exact good_sound (a := 8734) (b := 20705) sub' (by decide)
  · exact good_sound (a := 3590) (b := 24801) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16609) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 66 (extend g_s6 10 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)
  · exact good_sound (a := 1540) (b := 29179) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8730) (b := 21989) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_11
  · exact good_sound (a := 8730) (b := 17893) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4714) (b := 28053) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_4
  · exact good_sound (a := 4651) (b := 27668) sub' (by decide)
  · exact good_sound (a := 3590) (b := 28696) sub' (by decide)
  · exact good_sound (a := 4655) (b := 24592) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4651) (b := 28052) sub' (by decide)
  · exact good_sound (a := 4651) (b := 27924) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 4655) (b := 27664) sub' (by decide)
  · exact good_sound (a := 4655) (b := 26640) sub' (by decide)
  · exact good_sound (a := 3590) (b := 28688) sub' (by decide)
  · exact good_sound (a := 575) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 953) (b := 19526) sub' (by decide)
  · exact good_sound (a := 945) (b := 19526) sub' (by decide)
  · exact good_sound (a := 929) (b := 31838) sub' (by decide)
  · exact good_sound (a := 576) (b := 32191) sub' (by decide)
  · exact good_sound (a := 896) (b := 31871) sub' (by decide)
  · exact good_sound (a := 768) (b := 31999) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 7 _ sub' cert_2
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 5041) (b := 19526) sub' (by decide)
  · exact good_sound (a := 9121) (b := 19526) sub' (by decide)
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 67 (extend g_s3 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 68 (extend g_s3 8 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8734) (b := 16865) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3590) (b := 29177) sub' (by decide)
  · exact good_sound (a := 3590) (b := 25073) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16865) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16865) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16865) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 67 _ sub' cert_12
  · exact sound deg 2 68 _ sub' cert_13
  · exact good_sound (a := 8734) (b := 20961) sub' (by decide)
  · exact good_sound (a := 3590) (b := 25057) sub' (by decide)
  · exact good_sound (a := 8734) (b := 16865) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 69 (extend g_s2 11 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact good_sound (a := 3588) (b := 28923) sub' (by decide)
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8730) (b := 24037) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_14
  · exact good_sound (a := 8730) (b := 19941) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 70 (extend g_s1 13 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s1 13 12

private def g_s10 : Graph := extend g_s9 1 8

private def g_s11 : Graph := extend g_s10 7 9

private def g_s12 : Graph := extend g_s11 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 79 (extend g_s12 0 9) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31869) sub' (by decide)
  · exact good_sound (a := 770) (b := 28793) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4778) (b := 27989) sub' (by decide)
  · exact sound deg 6 79 _ sub' cert_16
  · exact good_sound (a := 770) (b := 31865) sub' (by decide)
  · exact good_sound (a := 770) (b := 30841) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)

private def g_s13 : Graph := extend g_s11 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 87 (extend g_s13 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 94 (extend g_s13 0 9) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31869) sub' (by decide)
  · exact good_sound (a := 770) (b := 28793) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 87 _ sub' cert_17
  · exact sound deg 6 94 _ sub' cert_18
  · exact good_sound (a := 770) (b := 31865) sub' (by decide)
  · exact good_sound (a := 770) (b := 30841) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 28785) sub' (by decide)
  · exact good_sound (a := 770) (b := 16481) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4650) (b := 28117) sub' (by decide)
  · exact good_sound (a := 770) (b := 31804) sub' (by decide)
  · exact good_sound (a := 770) (b := 28728) sub' (by decide)
  · exact good_sound (a := 770) (b := 28720) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact node_13 deg sub'
  · exact good_sound (a := 4650) (b := 28117) sub' (by decide)
  · exact good_sound (a := 770) (b := 31800) sub' (by decide)
  · exact good_sound (a := 770) (b := 30776) sub' (by decide)
  · exact good_sound (a := 770) (b := 28720) sub' (by decide)
  · exact good_sound (a := 770) (b := 28720) sub' (by decide)
  · exact good_sound (a := 770) (b := 16416) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 770) (b := 16609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 31997) sub' (by decide)
  · exact good_sound (a := 770) (b := 28921) sub' (by decide)
  · exact good_sound (a := 770) (b := 28913) sub' (by decide)
  · exact good_sound (a := 770) (b := 16609) sub' (by decide)
  · exact good_sound (a := 770) (b := 16609) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 770) (b := 31993) sub' (by decide)
  · exact good_sound (a := 770) (b := 30969) sub' (by decide)
  · exact good_sound (a := 770) (b := 28913) sub' (by decide)
  · exact good_sound (a := 770) (b := 28913) sub' (by decide)
  · exact good_sound (a := 770) (b := 16609) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 101 (extend g_s9 1 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12828) (b := 16611) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5037) (b := 24658) sub' (by decide)
  · exact good_sound (a := 12828) (b := 16611) sub' (by decide)
  · exact good_sound (a := 578) (b := 32189) sub' (by decide)
  · exact good_sound (a := 12828) (b := 16611) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 514) (b := 32253) sub' (by decide)
  · exact good_sound (a := 5037) (b := 27730) sub' (by decide)
  · exact good_sound (a := 5037) (b := 26706) sub' (by decide)
  · exact sound deg 2 101 _ sub' cert_19
  · exact good_sound (a := 957) (b := 24642) sub' (by decide)
  · exact good_sound (a := 957) (b := 16450) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12181) (b := 20586) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 11796) (b := 20715) sub' (by decide)
  · exact sound deg 6 70 _ sub' cert_15
  · exact good_sound (a := 11796) (b := 20715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 11860) (b := 20651) sub' (by decide)
  · exact good_sound (a := 12180) (b := 20587) sub' (by decide)
  · exact good_sound (a := 12052) (b := 20715) sub' (by decide)
  · exact good_sound (a := 11796) (b := 20715) sub' (by decide)
  · exact good_sound (a := 11796) (b := 20715) sub' (by decide)
  · exact good_sound (a := 11796) (b := 20715) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 102 (extend g_0 6 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4651) (b := 27732) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 4655) (b := 24656) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 4651) (b := 28116) sub' (by decide)
  · exact good_sound (a := 4651) (b := 27988) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4655) (b := 27728) sub' (by decide)
  · exact good_sound (a := 4655) (b := 26704) sub' (by decide)
  · exact sound deg 2 102 _ sub' cert_20
  · exact good_sound (a := 575) (b := 24640) sub' (by decide)
  · exact good_sound (a := 575) (b := 16448) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29770

theorem PEqualNP.Outside.L_lib_29770 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29770.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
