import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30252

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 8], [10, 12], [4, 11], [5, 14], [0, 15], [1, 7], [1, 2], [2, 9], [2, 10], [3, 4], [4, 13], [3, 10], [4, 5], [0, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 11 ∧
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
  a.testBit 10 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [101, 1, 102, 103, 0, 0, 104, 105, 2, 3, 4, 106, 107, 0, 108, 100]), (15, [0, 0, 109, 110, 111, 112, 113, 114, 115, 116, 111, 112, 117, 112, 118, 0]), (1, [119, 0, 0, 120, 119, 121, 122, 123, 0, 124, 119, 121, 125, 121, 126, 121]), (8, [127, 128, 0, 129, 127, 128, 130, 131, 0, 0, 127, 128, 132, 128, 133, 128]), (15, [0, 0, 109, 110, 5, 112, 113, 114, 27, 28, 29, 112, 117, 112, 97, 0]), (10, [134, 135, 136, 0, 0, 137, 138, 139, 140, 141, 0, 6, 142, 143, 144, 145]), (3, [146, 147, 148, 0, 0, 7, 149, 150, 151, 152, 153, 0, 154, 155, 156, 23]), (11, [157, 158, 159, 160, 0, 8, 161, 162, 163, 164, 15, 0, 165, 0, 166, 22]), (7, [167, 0, 0, 9, 167, 10, 167, 0, 168, 169, 170, 167, 13, 167, 167, 14]), (12, [171, 172, 172, 0, 171, 172, 171, 171, 172, 172, 0, 172, 0, 172, 171, 172]), (14, [0, 173, 174, 175, 175, 0, 11, 12, 176, 177, 175, 178, 179, 180, 0, 181]), (0, [0, 0, 182, 183, 184, 185, 0, 186, 187, 188, 189, 185, 190, 185, 184, 185]), (6, [191, 0, 192, 193, 194, 191, 0, 0, 195, 196, 197, 191, 198, 191, 194, 191]), (2, [199, 200, 0, 201, 199, 200, 199, 199, 200, 200, 0, 200, 0, 200, 199, 200]), (14, [0, 173, 174, 175, 175, 0, 202, 203, 176, 177, 175, 178, 179, 180, 0, 204]), (7, [167, 0, 0, 16, 167, 17, 167, 0, 168, 169, 170, 167, 20, 167, 167, 21]), (12, [171, 172, 172, 0, 171, 172, 171, 171, 172, 172, 0, 172, 0, 172, 171, 172]), (14, [0, 173, 174, 175, 175, 0, 18, 19, 176, 177, 175, 178, 179, 178, 0, 181]), (0, [0, 0, 182, 183, 184, 185, 0, 186, 187, 188, 189, 185, 190, 185, 184, 185]), (6, [191, 0, 192, 193, 194, 191, 0, 0, 195, 196, 197, 191, 198, 191, 194, 191]), (2, [199, 200, 0, 201, 199, 200, 199, 199, 200, 200, 0, 200, 0, 200, 199, 200]), (14, [0, 173, 174, 175, 175, 0, 202, 203, 176, 177, 175, 178, 179, 178, 0, 204]), (5, [0, 205, 206, 207, 208, 0, 209, 210, 211, 212, 208, 213, 214, 213, 215, 0]), (7, [216, 0, 0, 24, 216, 216, 216, 0, 168, 169, 170, 216, 25, 216, 216, 26]), (12, [217, 172, 172, 0, 217, 172, 217, 217, 172, 172, 0, 172, 0, 172, 217, 172]), (2, [218, 200, 0, 201, 218, 200, 218, 218, 200, 200, 0, 200, 0, 200, 218, 200]), (14, [0, 173, 174, 175, 175, 0, 219, 220, 176, 177, 175, 221, 179, 221, 0, 222]), (1, [223, 0, 0, 120, 223, 121, 224, 225, 0, 226, 223, 121, 125, 121, 223, 121]), (8, [227, 128, 0, 129, 227, 128, 228, 229, 0, 0, 227, 128, 132, 128, 227, 128]), (9, [30, 230, 0, 231, 34, 230, 55, 66, 230, 0, 0, 230, 232, 230, 94, 230]), (14, [0, 233, 234, 235, 235, 0, 236, 237, 238, 239, 235, 31, 240, 33, 0, 241]), (3, [242, 243, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0, 251, 252, 32, 253])]
private def br_1 : List (Nat × List Nat) := [(4, [254, 254, 255, 256, 0, 0, 257, 258, 254, 254, 259, 260, 261, 260, 0, 262]), (3, [242, 243, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0, 251, 252, 263, 253]), (10, [264, 265, 266, 0, 0, 267, 268, 269, 270, 141, 0, 35, 271, 143, 272, 273]), (3, [274, 36, 244, 0, 0, 245, 275, 247, 43, 51, 250, 0, 251, 252, 276, 253]), (5, [0, 37, 206, 207, 277, 0, 209, 210, 278, 279, 40, 277, 214, 277, 277, 0]), (7, [280, 0, 0, 38, 280, 280, 280, 0, 281, 282, 170, 280, 39, 280, 280, 280]), (12, [283, 172, 283, 0, 283, 283, 283, 283, 172, 172, 0, 283, 0, 283, 283, 283]), (2, [284, 200, 0, 201, 284, 284, 284, 284, 200, 200, 0, 284, 0, 284, 284, 284]), (7, [280, 0, 0, 41, 280, 280, 280, 0, 281, 282, 170, 280, 42, 280, 280, 280]), (12, [283, 172, 283, 0, 283, 283, 283, 283, 172, 172, 0, 283, 0, 283, 283, 283]), (2, [284, 200, 0, 201, 284, 284, 284, 284, 200, 200, 0, 284, 0, 284, 284, 284]), (1, [285, 0, 0, 120, 285, 121, 285, 285, 0, 286, 44, 121, 125, 121, 285, 121]), (5, [0, 45, 287, 287, 288, 0, 289, 290, 287, 291, 48, 292, 287, 292, 288, 0]), (7, [293, 0, 0, 46, 293, 293, 293, 0, 168, 294, 170, 293, 47, 293, 293, 293]), (12, [295, 172, 172, 0, 295, 172, 295, 295, 172, 172, 0, 172, 0, 172, 295, 172]), (2, [296, 200, 0, 201, 296, 200, 296, 296, 200, 200, 0, 200, 0, 200, 296, 200]), (7, [293, 0, 0, 49, 293, 293, 293, 0, 168, 294, 170, 293, 50, 293, 293, 293]), (12, [295, 172, 172, 0, 295, 172, 295, 295, 172, 172, 0, 172, 0, 172, 295, 172]), (2, [296, 200, 0, 201, 296, 200, 296, 296, 200, 200, 0, 200, 0, 200, 296, 200]), (8, [297, 297, 0, 129, 297, 297, 297, 297, 0, 0, 52, 297, 132, 297, 297, 297]), (12, [298, 298, 298, 0, 298, 298, 298, 298, 298, 53, 0, 298, 0, 298, 298, 298]), (7, [299, 0, 0, 172, 299, 299, 299, 0, 300, 169, 172, 299, 54, 299, 299, 299]), (2, [301, 301, 0, 201, 301, 301, 301, 301, 301, 200, 0, 301, 0, 301, 301, 301]), (11, [302, 303, 159, 160, 0, 56, 303, 303, 303, 303, 60, 0, 165, 0, 304, 65]), (14, [0, 233, 234, 235, 235, 0, 57, 237, 238, 239, 235, 58, 240, 305, 0, 241]), (0, [0, 0, 306, 307, 307, 185, 0, 308, 187, 188, 307, 185, 309, 310, 307, 185]), (3, [242, 243, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0, 251, 252, 59, 253]), (4, [254, 311, 255, 256, 0, 0, 311, 258, 311, 311, 259, 260, 261, 312, 0, 262]), (14, [0, 233, 234, 235, 235, 0, 61, 237, 238, 239, 235, 62, 240, 64, 0, 241]), (0, [0, 0, 306, 307, 307, 185, 0, 308, 187, 188, 307, 185, 309, 185, 307, 185]), (3, [242, 243, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0, 251, 252, 63, 253]), (4, [254, 311, 255, 256, 0, 0, 311, 258, 311, 311, 259, 260, 261, 260, 0, 262])]
private def br_2 : List (Nat × List Nat) := [(3, [242, 243, 244, 0, 0, 245, 246, 247, 248, 249, 250, 0, 251, 252, 263, 253]), (5, [0, 205, 313, 314, 314, 0, 209, 315, 211, 212, 314, 213, 316, 317, 318, 0]), (11, [302, 319, 159, 160, 0, 67, 303, 319, 319, 319, 79, 0, 165, 0, 304, 93]), (6, [320, 0, 321, 320, 320, 68, 0, 0, 195, 196, 320, 72, 322, 323, 320, 76]), (3, [69, 324, 244, 0, 0, 245, 325, 326, 327, 328, 250, 0, 251, 252, 71, 253]), (14, [0, 329, 234, 235, 242, 0, 70, 329, 329, 329, 235, 242, 240, 242, 0, 330]), (0, [0, 0, 331, 332, 333, 334, 0, 335, 187, 188, 332, 185, 336, 337, 338, 339]), (4, [254, 340, 255, 256, 0, 0, 311, 341, 342, 343, 259, 260, 261, 312, 0, 262]), (14, [0, 344, 234, 235, 235, 0, 73, 191, 345, 346, 235, 74, 240, 305, 0, 241]), (0, [0, 0, 347, 333, 333, 185, 0, 335, 187, 188, 333, 185, 348, 349, 333, 185]), (3, [242, 324, 244, 0, 0, 245, 246, 326, 327, 328, 250, 0, 251, 252, 75, 253]), (4, [254, 340, 255, 256, 0, 0, 350, 341, 342, 343, 259, 260, 261, 312, 0, 262]), (14, [0, 344, 234, 235, 235, 0, 351, 191, 345, 346, 235, 77, 240, 305, 0, 241]), (3, [242, 324, 244, 0, 0, 245, 352, 326, 327, 328, 250, 0, 251, 252, 78, 253]), (4, [254, 340, 255, 256, 0, 0, 353, 341, 342, 343, 259, 260, 261, 312, 0, 262]), (6, [320, 0, 321, 320, 320, 80, 0, 0, 195, 196, 320, 84, 322, 89, 320, 90]), (3, [81, 324, 244, 0, 0, 245, 325, 326, 327, 328, 250, 0, 251, 252, 83, 253]), (14, [0, 329, 234, 235, 242, 0, 82, 329, 329, 329, 235, 242, 240, 242, 0, 330]), (0, [0, 0, 331, 332, 333, 334, 0, 335, 187, 188, 332, 185, 336, 337, 338, 339]), (4, [254, 340, 255, 256, 0, 0, 311, 341, 342, 343, 259, 260, 261, 260, 0, 262]), (3, [85, 324, 244, 0, 0, 245, 86, 326, 327, 328, 250, 0, 251, 252, 88, 253]), (14, [0, 344, 234, 235, 242, 0, 354, 191, 345, 346, 235, 242, 240, 242, 0, 241]), (0, [0, 0, 347, 333, 333, 355, 0, 87, 356, 357, 333, 355, 348, 355, 333, 355]), (14, [0, 344, 234, 235, 235, 0, 335, 191, 345, 346, 235, 246, 240, 246, 0, 241]), (4, [254, 340, 255, 256, 0, 0, 350, 341, 342, 343, 259, 260, 261, 260, 0, 262]), (3, [358, 324, 244, 0, 0, 245, 359, 326, 327, 328, 250, 0, 251, 252, 360, 253]), (3, [91, 324, 244, 0, 0, 245, 352, 326, 327, 328, 250, 0, 251, 252, 92, 253]), (14, [0, 361, 234, 235, 242, 0, 351, 361, 361, 361, 235, 242, 240, 242, 0, 241]), (4, [254, 340, 255, 256, 0, 0, 353, 341, 342, 343, 259, 260, 261, 260, 0, 262]), (5, [0, 205, 313, 314, 314, 0, 209, 210, 211, 212, 314, 213, 316, 317, 318, 0]), (4, [362, 363, 364, 365, 0, 0, 366, 367, 368, 369, 259, 95, 370, 96, 0, 371]), (3, [372, 373, 244, 0, 0, 245, 374, 247, 375, 376, 250, 0, 251, 252, 260, 253])]
private def br_3 : List (Nat × List Nat) := [(3, [372, 373, 244, 0, 0, 245, 374, 247, 375, 376, 250, 0, 251, 252, 260, 253]), (4, [377, 378, 379, 380, 0, 0, 381, 382, 383, 384, 259, 98, 385, 99, 0, 386]), (3, [146, 147, 148, 0, 0, 387, 149, 150, 151, 152, 153, 0, 154, 155, 260, 388]), (3, [146, 147, 148, 0, 0, 387, 149, 150, 151, 152, 153, 0, 154, 155, 260, 388]), (5, [0, 389, 206, 207, 390, 0, 209, 210, 391, 392, 390, 213, 214, 213, 393, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(34610, 14541), (1843, 14348), (1079, 10248), (1843, 14540), (1843, 14476), (1087, 10240), (1079, 14344), (34610, 30925), (18195, 47148), (17431, 43048), (33840, 15118), (17439, 43040), (18195, 47340), (18195, 47276), (34608, 14350), (34352, 14606), (17431, 47144), (50224, 15118), (1075, 15116), (17621, 43050), (17629, 43042), (1139, 15116), (1203, 15116), (1587, 14604), (17621, 47146), (17459, 15116), (1331, 14860), (17629, 43298), (17621, 43306), (1395, 14860), (1459, 14860), (17621, 47402)]
private def lf_1 : List (Nat × Nat) := [(17715, 14860), (1031, 59440), (1030, 59440), (1028, 59440), (34594, 30941), (1094, 59440), (1156, 59440), (1284, 59440), (1536, 63999), (5120, 59440), (9216, 56319), (17415, 43056), (34562, 30973), (1039, 59440), (1038, 59440), (1036, 59440), (1102, 59440), (1164, 59440), (1292, 59440), (1544, 59440), (1032, 59440), (5128, 59440), (9224, 51248), (17423, 43056), (33840, 7119), (33840, 6926), (33840, 6156), (33840, 2056), (33840, 7118), (33840, 7054), (33840, 6924), (33840, 6668)]
private def lf_2 : List (Nat × Nat) := [(33840, 6152), (33840, 23503), (33838, 26833), (18385, 47150), (18129, 47406), (17617, 47918), (34602, 30933), (17625, 47910), (17438, 43233), (17436, 43233), (17432, 43233), (17692, 43233), (17944, 43233), (1071, 26640), (21528, 43233), (25624, 35041), (50200, 10465), (18258, 47149), (17494, 43049), (33838, 26641), (17502, 43041), (17502, 43169), (18193, 47150), (17937, 47406), (17425, 47918), (17494, 47145), (17564, 43105), (18322, 47213), (17556, 43113), (33838, 26705), (18257, 47150), (18001, 47406)]
private def lf_3 : List (Nat × Nat) := [(17489, 47918), (17556, 47209), (34602, 26837), (21721, 43814), (21713, 43822), (1071, 59600), (1071, 59536), (1071, 59408), (1842, 39117), (18195, 14380), (17431, 10280), (1072, 39887), (18195, 14572), (18195, 14508), (1840, 39119), (1584, 39375), (17439, 10272), (17431, 14376), (17456, 39887), (33806, 26865), (34570, 30965), (34570, 26869), (50384, 15151), (50320, 15215), (33807, 26640), (50192, 15343), (17427, 47916), (17491, 47916), (17555, 47916), (17939, 47404), (17683, 47660), (17747, 47660)]
private def lf_4 : List (Nat × Nat) := [(17811, 47660), (17629, 43810), (17621, 43818), (17621, 47914), (18194, 47341), (17436, 44003), (17432, 44003), (17628, 43811), (17564, 43875), (18192, 47343), (17936, 47599), (21528, 44003), (50200, 11235), (1039, 26640), (1038, 26640), (1036, 60403), (33832, 27603), (1102, 26640), (1164, 60275), (1292, 26640), (1544, 26640), (1032, 60403), (5128, 60403), (9224, 52211), (33800, 27635), (50216, 11219), (1052, 44003), (1048, 44003), (1244, 43811), (1180, 43875), (1040, 64495), (17423, 10256)]
private def lf_5 : List (Nat × Nat) := [(5144, 44003), (33816, 11235), (25608, 35827), (1221, 60210), (1794, 63741), (1028, 60403), (33824, 31711), (1220, 60211), (1156, 60275), (1792, 63743), (5120, 60403), (17605, 43826), (33792, 31743), (1229, 60210), (1228, 60211), (17613, 43826), (1038, 26672), (1038, 27440), (1038, 27184), (1038, 59633), (1038, 60401), (1038, 60145), (1802, 63733), (1802, 59637), (1292, 59635), (1292, 60147), (17427, 15148), (1292, 26672), (17427, 15340), (17427, 15276), (1292, 27184), (17435, 10272)]
private def lf_6 : List (Nat × Nat) := [(1292, 59633), (1292, 60145), (1800, 63735), (1800, 59639), (1544, 59891), (1544, 63991), (1544, 59633), (17881, 47654), (1544, 59895), (33848, 3011), (33848, 3010), (33848, 19395), (25624, 35811), (17437, 44002), (17433, 44002), (17565, 43874), (21529, 44002), (25625, 35810), (50216, 11218), (9240, 35811), (1084, 35779), (1080, 35779), (1212, 35651), (5176, 35779), (9272, 35779), (17464, 35779), (33848, 2946), (17497, 43938), (17501, 43938), (21593, 43938), (25689, 35746), (1038, 59505)]
private def lf_7 : List (Nat × Nat) := [(33896, 27539), (1164, 59505), (1292, 59505), (1544, 59505), (1129, 27538), (1129, 60306), (1037, 60402), (1033, 60402), (17433, 43938), (1065, 27602), (18258, 47277), (5129, 60402), (9225, 52210), (17417, 43954), (33801, 27602), (1054, 43105), (1180, 43105), (1308, 43105), (1560, 43105), (17438, 43105), (17692, 43105), (17944, 43105), (17437, 43938), (21529, 43938), (25625, 35746), (17423, 10320), (50264, 11171), (33864, 27571), (33880, 11171), (1039, 26704), (1102, 59441), (18193, 47342)]
private def lf_8 : List (Nat × Nat) := [(17937, 47598), (9289, 52146), (9288, 52147), (25673, 35762), (33865, 27538), (1245, 60194), (1810, 47341), (1052, 60387), (1048, 60387), (1244, 60195), (1180, 60259), (1808, 47343), (1552, 47599), (5144, 60387), (33816, 27619), (1039, 10256), (1038, 10256), (1102, 10256), (1292, 10256), (1544, 10256), (1055, 59424), (1054, 59424), (1052, 59424), (1048, 59424), (1118, 59424), (1180, 59424), (1308, 59424), (1560, 59424), (5144, 59424), (34578, 14573), (1071, 10256), (33807, 10256)]
private def lf_9 : List (Nat × Nat) := [(1842, 47309), (1072, 48079), (1840, 47311), (1584, 47567), (17456, 48079)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 101 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 101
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 13 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 13 10

private def g_s2 : Graph := extend g_s1 15 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_s2 10 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1031) (b := 59440) sub' (by decide)
  · exact good_sound (a := 1030) (b := 59440) sub' (by decide)
  · exact good_sound (a := 1028) (b := 59440) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34594) (b := 30941) sub' (by decide)
  · exact good_sound (a := 1094) (b := 59440) sub' (by decide)
  · exact good_sound (a := 1156) (b := 59440) sub' (by decide)
  · exact good_sound (a := 1284) (b := 59440) sub' (by decide)
  · exact good_sound (a := 1536) (b := 63999) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 6 _ sub' cert_3
  · exact good_sound (a := 5120) (b := 59440) sub' (by decide)
  · exact good_sound (a := 9216) (b := 56319) sub' (by decide)
  · exact good_sound (a := 17415) (b := 43056) sub' (by decide)
  · exact good_sound (a := 34562) (b := 30973) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 27 (extend g_s1 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 28 (extend g_s1 15 9) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s1 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 30 (extend g_s3 9 0) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 35 (extend g_s4 10 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1221) (b := 60210) sub' (by decide)
  · exact good_sound (a := 1794) (b := 63741) sub' (by decide)
  · exact good_sound (a := 1028) (b := 60403) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33824) (b := 31711) sub' (by decide)
  · exact good_sound (a := 1220) (b := 60211) sub' (by decide)
  · exact good_sound (a := 1156) (b := 60275) sub' (by decide)
  · exact good_sound (a := 1792) (b := 63743) sub' (by decide)
  · exact good_sound (a := 1536) (b := 63999) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 35 _ sub' cert_7
  · exact good_sound (a := 5120) (b := 60403) sub' (by decide)
  · exact good_sound (a := 9216) (b := 56319) sub' (by decide)
  · exact good_sound (a := 17605) (b := 43826) sub' (by decide)
  · exact good_sound (a := 33792) (b := 31743) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 55 (extend g_s3 9 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s3 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 67 (extend g_s5 11 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 79 (extend g_s5 11 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 93 (extend g_s5 11 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33848) (b := 3011) sub' (by decide)
  · exact good_sound (a := 33848) (b := 2946) sub' (by decide)
  · exact good_sound (a := 33840) (b := 6156) sub' (by decide)
  · exact good_sound (a := 33840) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 67 _ sub' cert_9
  · exact good_sound (a := 33848) (b := 3010) sub' (by decide)
  · exact good_sound (a := 33848) (b := 2946) sub' (by decide)
  · exact good_sound (a := 33848) (b := 2946) sub' (by decide)
  · exact good_sound (a := 33848) (b := 2946) sub' (by decide)
  · exact sound deg 5 79 _ sub' cert_10
  · exact absurd rfl hne
  · exact good_sound (a := 33840) (b := 6152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33848) (b := 19395) sub' (by decide)
  · exact sound deg 2 93 _ sub' cert_11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 94 (extend g_s3 9 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 30 _ sub' cert_6
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17621) (b := 43818) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)
  · exact sound deg 5 55 _ sub' cert_8
  · exact node_5 deg sub'
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)
  · exact good_sound (a := 17621) (b := 47914) sub' (by decide)
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)
  · exact sound deg 3 94 _ sub' cert_12
  · exact good_sound (a := 17629) (b := 43810) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 97 (extend g_s1 15 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18195) (b := 47148) sub' (by decide)
  · exact good_sound (a := 17431) (b := 43048) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 17439) (b := 43040) sub' (by decide)
  · exact good_sound (a := 18195) (b := 47340) sub' (by decide)
  · exact good_sound (a := 18195) (b := 47276) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_4
  · exact sound deg 2 28 _ sub' cert_5
  · exact node_3 deg sub'
  · exact good_sound (a := 17439) (b := 43040) sub' (by decide)
  · exact good_sound (a := 17431) (b := 47144) sub' (by decide)
  · exact good_sound (a := 17439) (b := 43040) sub' (by decide)
  · exact sound deg 3 97 _ sub' cert_13
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 100 (extend g_0 13 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34610) (b := 14541) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1843) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1079) (b := 10248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1843) (b := 14540) sub' (by decide)
  · exact good_sound (a := 1843) (b := 14476) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact sound deg 2 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 1087) (b := 10240) sub' (by decide)
  · exact good_sound (a := 1079) (b := 14344) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34610) (b := 30925) sub' (by decide)
  · exact sound deg 2 100 _ sub' cert_14

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30252

theorem PEqualNP.Outside.L_lib_30252 : let N : List (List ℕ) := [[1, 6], [2, 8], [10, 12], [4, 11], [5, 14], [0, 15], [1, 7], [1, 2], [2, 9], [2, 10], [3, 4], [4, 13], [3, 10], [4, 5], [0, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30252.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
