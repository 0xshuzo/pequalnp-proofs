import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30273

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 13], [5, 14], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 7 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 98, 0, 0, 99, 19, 98, 20, 42, 100, 0, 101, 102, 97, 103, 98]), (13, [2, 104, 105, 105, 0, 0, 104, 105, 105, 105, 104, 105, 105, 0, 106, 104]), (3, [3, 107, 108, 0, 0, 11, 107, 108, 108, 108, 107, 108, 108, 0, 109, 107]), (15, [0, 0, 110, 111, 112, 113, 114, 4, 115, 116, 10, 117, 118, 119, 120, 0]), (5, [0, 5, 121, 121, 121, 0, 0, 121, 121, 121, 7, 121, 121, 121, 121, 122]), (0, [0, 0, 123, 124, 125, 6, 126, 0, 127, 128, 129, 130, 131, 132, 133, 134]), (14, [135, 136, 136, 136, 136, 0, 0, 136, 136, 136, 136, 136, 136, 136, 0, 137]), (0, [0, 0, 123, 124, 125, 8, 126, 0, 127, 128, 9, 130, 131, 132, 133, 134]), (1, [138, 0, 0, 139, 140, 141, 138, 142, 142, 142, 0, 143, 144, 145, 146, 147]), (1, [138, 0, 0, 139, 140, 148, 138, 149, 149, 149, 0, 143, 144, 145, 146, 150]), (1, [151, 0, 0, 152, 153, 141, 154, 155, 155, 156, 0, 157, 158, 159, 160, 154]), (15, [0, 0, 161, 162, 112, 113, 114, 12, 163, 164, 18, 165, 166, 167, 120, 0]), (5, [0, 13, 121, 121, 121, 0, 0, 121, 121, 121, 15, 121, 121, 121, 121, 122]), (0, [0, 0, 123, 168, 125, 14, 126, 0, 127, 128, 129, 130, 131, 132, 133, 134]), (14, [169, 136, 136, 136, 136, 0, 0, 136, 136, 136, 136, 136, 136, 136, 0, 137]), (0, [0, 0, 123, 168, 125, 16, 126, 0, 127, 128, 17, 130, 131, 132, 133, 134]), (1, [138, 0, 0, 170, 140, 141, 138, 142, 142, 142, 0, 143, 144, 145, 146, 147]), (1, [138, 0, 0, 170, 140, 148, 138, 149, 149, 149, 0, 143, 144, 145, 146, 150]), (1, [171, 0, 0, 152, 153, 141, 154, 172, 172, 156, 0, 157, 158, 173, 160, 154]), (13, [174, 104, 175, 175, 0, 0, 104, 175, 175, 175, 104, 175, 175, 0, 106, 104]), (0, [0, 0, 176, 177, 178, 179, 180, 0, 181, 182, 21, 183, 184, 185, 186, 187]), (15, [0, 0, 188, 189, 190, 191, 114, 22, 192, 193, 41, 194, 195, 196, 120, 0]), (12, [197, 198, 199, 0, 0, 200, 23, 199, 199, 199, 39, 199, 0, 201, 40, 202]), (6, [0, 24, 203, 204, 205, 206, 0, 31, 207, 208, 38, 209, 210, 211, 212, 0]), (9, [213, 0, 0, 214, 214, 215, 25, 216, 216, 0, 217, 29, 30, 218, 214, 219]), (14, [220, 221, 222, 26, 222, 0, 0, 222, 222, 222, 27, 222, 222, 28, 0, 223]), (1, [224, 0, 0, 225, 225, 226, 227, 228, 228, 229, 0, 230, 231, 232, 225, 233]), (1, [234, 0, 0, 235, 236, 237, 227, 228, 228, 238, 0, 239, 240, 241, 242, 243]), (1, [224, 0, 0, 225, 244, 226, 227, 228, 228, 229, 0, 230, 231, 244, 244, 233]), (2, [245, 246, 0, 0, 247, 248, 249, 250, 250, 250, 251, 0, 252, 253, 254, 255]), (11, [256, 257, 258, 0, 259, 260, 261, 258, 258, 258, 262, 0, 0, 263, 264, 265]), (9, [266, 0, 0, 267, 267, 268, 32, 216, 216, 0, 217, 36, 37, 269, 267, 219])]
private def br_1 : List (Nat × List Nat) := [(14, [135, 221, 222, 33, 222, 0, 0, 222, 222, 222, 34, 222, 222, 35, 0, 223]), (1, [224, 0, 0, 225, 225, 226, 224, 228, 228, 229, 0, 230, 231, 232, 225, 233]), (1, [234, 0, 0, 235, 270, 237, 234, 228, 228, 238, 0, 239, 240, 241, 271, 243]), (1, [224, 0, 0, 225, 244, 226, 224, 228, 228, 229, 0, 230, 231, 244, 244, 233]), (2, [272, 246, 0, 0, 273, 274, 275, 250, 250, 250, 276, 0, 277, 278, 279, 255]), (11, [280, 257, 258, 0, 281, 282, 283, 258, 258, 258, 284, 0, 0, 285, 286, 265]), (1, [287, 0, 0, 288, 289, 290, 291, 228, 228, 228, 0, 292, 293, 294, 295, 296]), (1, [297, 0, 0, 298, 299, 300, 297, 228, 228, 301, 0, 302, 303, 304, 305, 306]), (4, [307, 308, 309, 310, 0, 0, 310, 309, 309, 309, 310, 309, 309, 311, 0, 312]), (1, [151, 0, 0, 313, 270, 314, 291, 228, 228, 228, 0, 302, 303, 315, 271, 296]), (15, [0, 0, 188, 189, 190, 191, 114, 43, 316, 317, 96, 194, 195, 196, 120, 0]), (0, [0, 0, 176, 177, 178, 179, 180, 0, 44, 62, 76, 183, 184, 185, 186, 187]), (7, [318, 0, 319, 320, 321, 322, 45, 0, 0, 61, 323, 324, 325, 326, 327, 328]), (6, [0, 46, 203, 204, 205, 206, 0, 53, 329, 330, 60, 331, 332, 211, 212, 0]), (12, [333, 47, 199, 0, 0, 334, 50, 199, 199, 199, 51, 199, 0, 335, 52, 202]), (9, [336, 0, 0, 337, 338, 339, 336, 216, 216, 0, 217, 48, 49, 340, 341, 219]), (2, [245, 342, 0, 0, 343, 248, 344, 250, 250, 250, 342, 0, 345, 253, 346, 255]), (11, [256, 347, 258, 0, 348, 260, 349, 258, 258, 258, 347, 0, 0, 263, 350, 265]), (14, [220, 351, 222, 351, 222, 0, 0, 222, 222, 222, 351, 222, 222, 351, 0, 223]), (9, [336, 0, 0, 337, 338, 339, 336, 216, 216, 0, 217, 352, 353, 340, 341, 219]), (4, [354, 355, 309, 355, 0, 0, 356, 309, 309, 309, 355, 309, 309, 355, 0, 312]), (12, [197, 54, 199, 0, 0, 200, 57, 199, 199, 199, 58, 199, 0, 201, 59, 202]), (9, [336, 0, 0, 337, 338, 339, 336, 216, 216, 0, 217, 55, 56, 340, 341, 219]), (2, [272, 342, 0, 0, 357, 274, 358, 250, 250, 250, 342, 0, 345, 278, 359, 255]), (11, [280, 347, 258, 0, 360, 282, 361, 258, 258, 258, 347, 0, 0, 285, 362, 265]), (14, [135, 351, 222, 351, 222, 0, 0, 222, 222, 222, 351, 222, 222, 351, 0, 223]), (9, [336, 0, 0, 337, 338, 339, 336, 216, 216, 0, 217, 352, 353, 340, 341, 219]), (4, [307, 355, 309, 355, 0, 0, 310, 309, 309, 309, 355, 309, 309, 355, 0, 312]), (1, [287, 0, 0, 363, 364, 290, 154, 365, 366, 367, 0, 368, 369, 294, 160, 370]), (8, [371, 372, 0, 373, 374, 375, 372, 376, 0, 0, 377, 378, 379, 380, 381, 382]), (7, [318, 0, 319, 320, 321, 322, 63, 0, 0, 75, 323, 324, 325, 326, 327, 328]), (12, [197, 64, 199, 0, 0, 200, 72, 199, 199, 199, 73, 199, 0, 201, 74, 202])]
private def br_2 : List (Nat × List Nat) := [(8, [371, 383, 0, 384, 385, 375, 65, 376, 0, 0, 377, 386, 387, 380, 388, 382]), (6, [0, 66, 203, 389, 390, 391, 0, 69, 392, 330, 393, 331, 332, 394, 212, 0]), (9, [395, 0, 0, 396, 397, 398, 395, 216, 216, 0, 217, 67, 68, 399, 400, 219]), (2, [245, 401, 0, 0, 343, 248, 344, 250, 250, 250, 401, 0, 402, 253, 346, 255]), (11, [256, 403, 258, 0, 348, 260, 349, 258, 258, 258, 403, 0, 0, 263, 350, 265]), (9, [395, 0, 0, 396, 397, 398, 395, 216, 216, 0, 217, 70, 71, 399, 400, 219]), (2, [272, 401, 0, 0, 357, 274, 358, 250, 250, 250, 401, 0, 402, 278, 359, 255]), (11, [280, 403, 258, 0, 360, 282, 361, 258, 258, 258, 403, 0, 0, 285, 362, 265]), (14, [135, 404, 222, 404, 222, 0, 0, 222, 222, 222, 404, 222, 222, 404, 0, 223]), (9, [395, 0, 0, 396, 397, 398, 395, 216, 216, 0, 217, 352, 353, 399, 400, 219]), (4, [307, 405, 309, 405, 0, 0, 310, 309, 309, 309, 405, 309, 309, 405, 0, 312]), (8, [371, 383, 0, 373, 374, 375, 372, 376, 0, 0, 377, 378, 379, 380, 381, 382]), (7, [318, 0, 319, 323, 321, 322, 77, 0, 0, 95, 323, 324, 325, 326, 327, 328]), (6, [0, 78, 203, 204, 205, 206, 0, 86, 329, 330, 94, 331, 332, 211, 212, 0]), (12, [333, 198, 199, 0, 0, 334, 79, 199, 199, 199, 84, 199, 0, 335, 85, 202]), (9, [213, 0, 0, 214, 214, 215, 80, 216, 216, 0, 217, 82, 83, 218, 214, 219]), (14, [220, 221, 222, 406, 222, 0, 0, 222, 222, 222, 81, 222, 222, 406, 0, 223]), (1, [234, 0, 0, 235, 236, 237, 227, 228, 228, 238, 0, 239, 240, 241, 242, 243]), (2, [245, 246, 0, 0, 247, 248, 249, 250, 250, 250, 251, 0, 252, 253, 254, 255]), (11, [256, 257, 258, 0, 259, 260, 261, 258, 258, 258, 262, 0, 0, 263, 264, 265]), (1, [297, 0, 0, 298, 299, 300, 227, 228, 228, 301, 0, 407, 408, 304, 305, 306]), (4, [354, 308, 309, 356, 0, 0, 356, 309, 309, 309, 356, 309, 309, 409, 0, 312]), (12, [197, 198, 199, 0, 0, 200, 87, 199, 199, 199, 92, 199, 0, 201, 93, 202]), (9, [266, 0, 0, 267, 267, 268, 88, 216, 216, 0, 217, 90, 91, 269, 267, 219]), (14, [135, 221, 222, 406, 222, 0, 0, 222, 222, 222, 89, 222, 222, 406, 0, 223]), (1, [234, 0, 0, 235, 270, 237, 234, 228, 228, 238, 0, 239, 240, 241, 271, 243]), (2, [272, 246, 0, 0, 273, 274, 275, 250, 250, 250, 276, 0, 277, 278, 279, 255]), (11, [280, 257, 258, 0, 281, 282, 283, 258, 258, 258, 284, 0, 0, 285, 286, 265]), (1, [297, 0, 0, 298, 299, 300, 297, 228, 228, 301, 0, 302, 303, 304, 305, 306]), (4, [307, 308, 309, 310, 0, 0, 310, 309, 309, 309, 310, 309, 309, 311, 0, 312]), (1, [287, 0, 0, 363, 270, 290, 291, 228, 228, 228, 0, 302, 303, 294, 271, 296]), (8, [410, 372, 0, 411, 374, 412, 372, 376, 0, 0, 377, 378, 379, 413, 381, 382])]
private def br_3 : List (Nat × List Nat) := [(1, [151, 0, 0, 313, 364, 314, 154, 155, 155, 156, 0, 368, 369, 315, 160, 154]), (3, [414, 107, 415, 0, 0, 416, 107, 415, 415, 415, 107, 415, 415, 0, 109, 107])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(33858, 31677), (50258, 15277), (34370, 31165), (56402, 9133), (54354, 11181), (50242, 15293), (42058, 23477), (1091, 15244), (58442, 7093), (33866, 23477), (1091, 7052), (50250, 7093), (32892, 1923), (32888, 1923), (32880, 16271), (32864, 16271), (32832, 32703), (33148, 1155), (33404, 1155), (34936, 1923), (36984, 1923), (41056, 8079), (49216, 16319), (1091, 31676), (1091, 64444), (22613, 10154), (73, 24502), (16465, 16302), (65, 32702), (22869, 9386), (23125, 9386), (1089, 31678)]
private def lf_1 : List (Nat × Nat) := [(22609, 10158), (20561, 12206), (8257, 24510), (16449, 16318), (32833, 32702), (42090, 23445), (97, 32670), (97, 65438), (67, 32700), (75, 24500), (16467, 16300), (32866, 15245), (97, 898), (22611, 10156), (20563, 12204), (8259, 24508), (16451, 16316), (97, 33666), (32866, 16269), (1089, 898), (1089, 33666), (33916, 899), (40052, 9099), (32882, 15245), (32834, 31677), (33916, 898), (33346, 31165), (39026, 9101), (36978, 11149), (41058, 7053), (49218, 15293), (32876, 1923)]
private def lf_2 : List (Nat × Nat) := [(32872, 1923), (33132, 1155), (33388, 1155), (34920, 1923), (36968, 1923), (41056, 1923), (8265, 24502), (33898, 23445), (8267, 24500), (33900, 899), (33900, 898), (57426, 7085), (33890, 15245), (1123, 15244), (125, 1922), (121, 1922), (113, 1922), (97, 1922), (65, 1922), (381, 1154), (637, 1154), (2169, 1922), (4217, 1922), (8289, 1922), (16449, 1922), (32833, 1922), (32892, 1922), (32888, 1922), (32880, 1922), (32864, 1922), (33148, 1154), (33404, 1154)]
private def lf_3 : List (Nat × Nat) := [(34936, 1922), (36984, 1922), (41056, 1922), (33914, 7045), (1145, 7046), (1147, 7044), (50266, 7077), (50266, 15269), (1147, 39812), (124, 1922), (120, 1922), (112, 1922), (96, 1922), (380, 1154), (636, 1154), (6208, 26559), (4160, 28607), (8288, 1922), (16448, 16319), (126, 1921), (6214, 26553), (16478, 1953), (127, 896), (127, 1920), (16478, 10145), (127, 33664), (9322, 23445), (9321, 23446), (9323, 23444), (9323, 56212), (67, 31644), (7237, 25498)]
private def lf_4 : List (Nat × Nat) := [(99, 31644), (66, 32701), (1149, 898), (579, 31132), (6211, 25500), (4163, 27548), (8291, 23452), (32835, 31644), (67, 32668), (8299, 24468), (16466, 16301), (99, 32668), (579, 32156), (6211, 26524), (4163, 28572), (8291, 24476), (16450, 16317), (32835, 32668), (7237, 25490), (1146, 901), (1145, 902), (16470, 16297), (17498, 933), (70, 32697), (1147, 900), (1094, 31673), (4166, 28601), (17498, 9125), (16454, 16313), (1147, 33668), (1146, 2949), (1145, 2950)]
private def lf_5 : List (Nat × Nat) := [(1147, 2948), (18518, 14249), (17498, 2981), (2118, 30649), (3142, 29625), (17498, 11173), (18502, 14265), (1147, 35716), (32894, 1921), (38982, 26553), (49246, 1953), (49246, 10145), (49234, 16301), (49218, 16317), (33914, 901), (49238, 16297), (50266, 933), (32838, 32697), (33862, 31673), (36934, 28601), (50266, 9125), (49222, 16313), (33914, 2949), (51286, 14249), (50266, 2981), (34886, 30649), (35910, 29625), (50266, 11173), (51270, 14265), (1148, 899), (7236, 25531), (7236, 17331)]
private def lf_6 : List (Nat × Nat) := [(17500, 931), (32834, 32701), (38978, 26557), (36930, 28605), (17500, 9123), (7236, 17315), (1149, 33666), (67, 8068), (123, 8068), (115, 8068), (99, 8068), (579, 7556), (55378, 10157), (53330, 12205), (8291, 8068), (16451, 8068), (32835, 8068), (42090, 7061), (9321, 7062), (9323, 7060), (33882, 23461), (42074, 23461), (9323, 39828), (56404, 9131), (50268, 931), (50268, 9123), (55636, 9387), (55892, 9387), (32894, 129), (34626, 30909), (55382, 8361), (34626, 16561)]
private def lf_7 : List (Nat × Nat) := [(49246, 161), (55382, 9385), (34626, 30905), (34626, 28857), (49246, 8353), (34626, 16545), (127, 32896), (22868, 9387), (23124, 9387), (2168, 1922), (4216, 1922), (1146, 7045), (17498, 7077), (17498, 15269), (833, 7302), (889, 7302), (881, 7302), (865, 7302), (9057, 7302), (17217, 7302), (2937, 1158), (16470, 15273), (70, 31673), (2937, 5254), (16454, 15289), (4985, 3206), (18518, 13225), (2118, 29625), (18502, 13241), (6469, 25754), (127, 8064), (127, 6016)]
private def lf_8 : List (Nat × Nat) := [(9322, 7061), (22853, 9370), (1114, 23461), (49238, 15273), (32838, 31673), (49222, 15289), (51286, 13225), (34886, 29625), (51270, 13241), (23636, 9131), (49234, 15277), (381, 130), (1148, 898), (381, 642), (55378, 9133), (53330, 11181), (381, 32898), (32894, 385), (34114, 31421), (55382, 8617), (50514, 15021), (49246, 417), (127, 384), (127, 1408), (56658, 8877), (54610, 10925), (49246, 8609), (50498, 15037), (127, 33152), (637, 1410), (38982, 25017), (38982, 16817)]
private def lf_9 : List (Nat × Nat) := [(637, 7554), (637, 5506), (38982, 16801), (120, 8070), (112, 8070), (96, 8070), (320, 32447), (1344, 31423), (8288, 8070), (577, 7558), (633, 7558), (625, 7558), (609, 7558), (8801, 7558), (16961, 7558), (2681, 1414), (2681, 5510), (4729, 3462), (6725, 25754), (23109, 9370), (1857, 30878), (22610, 10157), (20562, 12205), (9306, 23461), (32894, 1409), (55382, 9641), (49246, 1441), (49246, 9633), (42082, 7053), (9315, 7052), (58450, 7085)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 98 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 98
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 13 0) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 42058) (b := 23477) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42058) (b := 23477) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact good_sound (a := 42058) (b := 23477) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact good_sound (a := 1091) (b := 15244) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 58442) (b := 7093) sub' (by decide)
  · exact good_sound (a := 42058) (b := 23477) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_0 10 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 10 7

private def g_s3 : Graph := extend g_s2 0 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 22 (extend g_s3 15 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 41 (extend g_s3 15 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32892) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32888) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32880) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32864) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32832) (b := 32703) sub' (by decide)
  · exact sound deg 6 22 _ sub' cert_2
  · exact good_sound (a := 33148) (b := 1154) sub' (by decide)
  · exact good_sound (a := 33404) (b := 1154) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_3
  · exact good_sound (a := 34936) (b := 1922) sub' (by decide)
  · exact good_sound (a := 36984) (b := 1922) sub' (by decide)
  · exact good_sound (a := 41056) (b := 1922) sub' (by decide)
  · exact good_sound (a := 49216) (b := 16319) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 125) (b := 1922) sub' (by decide)
  · exact good_sound (a := 121) (b := 1922) sub' (by decide)
  · exact good_sound (a := 113) (b := 1922) sub' (by decide)
  · exact good_sound (a := 97) (b := 1922) sub' (by decide)
  · exact good_sound (a := 65) (b := 1922) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 381) (b := 1154) sub' (by decide)
  · exact good_sound (a := 637) (b := 1154) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2169) (b := 1922) sub' (by decide)
  · exact good_sound (a := 4217) (b := 1922) sub' (by decide)
  · exact good_sound (a := 8289) (b := 1922) sub' (by decide)
  · exact good_sound (a := 16449) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32833) (b := 1922) sub' (by decide)

private def g_s4 : Graph := extend g_0 10 8

private def g_s5 : Graph := extend g_s4 15 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 44 (extend g_s5 0 8) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 63 (extend g_s6 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 75 (extend g_s6 7 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32894) (b := 129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34626) (b := 30909) sub' (by decide)
  · exact good_sound (a := 55382) (b := 8361) sub' (by decide)
  · exact good_sound (a := 34626) (b := 16561) sub' (by decide)
  · exact good_sound (a := 49246) (b := 161) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 75 _ sub' cert_6
  · exact good_sound (a := 55382) (b := 9385) sub' (by decide)
  · exact good_sound (a := 34626) (b := 30905) sub' (by decide)
  · exact good_sound (a := 34626) (b := 28857) sub' (by decide)
  · exact good_sound (a := 49246) (b := 8353) sub' (by decide)
  · exact good_sound (a := 34626) (b := 16545) sub' (by decide)
  · exact good_sound (a := 127) (b := 32896) sub' (by decide)

private def g_s7 : Graph := extend g_s5 0 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 77 (extend g_s7 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 95 (extend g_s7 7 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32894) (b := 129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34626) (b := 30909) sub' (by decide)
  · exact good_sound (a := 55382) (b := 9385) sub' (by decide)
  · exact good_sound (a := 34626) (b := 16561) sub' (by decide)
  · exact good_sound (a := 49246) (b := 161) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 95 _ sub' cert_8
  · exact good_sound (a := 55382) (b := 9385) sub' (by decide)
  · exact good_sound (a := 34626) (b := 30905) sub' (by decide)
  · exact good_sound (a := 34626) (b := 28857) sub' (by decide)
  · exact good_sound (a := 49246) (b := 8353) sub' (by decide)
  · exact good_sound (a := 34626) (b := 16545) sub' (by decide)
  · exact good_sound (a := 127) (b := 32896) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 125) (b := 1922) sub' (by decide)
  · exact good_sound (a := 121) (b := 1922) sub' (by decide)
  · exact good_sound (a := 113) (b := 1922) sub' (by decide)
  · exact good_sound (a := 97) (b := 1922) sub' (by decide)
  · exact good_sound (a := 65) (b := 1922) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 44 _ sub' cert_4
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 2169) (b := 1922) sub' (by decide)
  · exact good_sound (a := 4217) (b := 1922) sub' (by decide)
  · exact good_sound (a := 8289) (b := 1922) sub' (by decide)
  · exact good_sound (a := 16449) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32833) (b := 1922) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 96 (extend g_s4 15 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32892) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32888) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32880) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32864) (b := 1922) sub' (by decide)
  · exact good_sound (a := 32832) (b := 32703) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 55636) (b := 9387) sub' (by decide)
  · exact good_sound (a := 55892) (b := 9387) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_9
  · exact good_sound (a := 34936) (b := 1922) sub' (by decide)
  · exact good_sound (a := 36984) (b := 1922) sub' (by decide)
  · exact good_sound (a := 41056) (b := 1922) sub' (by decide)
  · exact good_sound (a := 49216) (b := 16319) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 97 (extend g_0 10 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 33858) (b := 31677) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 50258) (b := 15277) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_1
  · exact good_sound (a := 33858) (b := 31677) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 34370) (b := 31165) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 56402) (b := 9133) sub' (by decide)
  · exact good_sound (a := 54354) (b := 11181) sub' (by decide)
  · exact sound deg 2 97 _ sub' cert_10
  · exact good_sound (a := 50242) (b := 15293) sub' (by decide)
  · exact good_sound (a := 33858) (b := 31677) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30273

theorem PEqualNP.Outside.L_lib_30273 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 13], [5, 14], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30273.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
