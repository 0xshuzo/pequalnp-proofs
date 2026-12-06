import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29834

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 134, 1, 134, 52, 134, 0, 135, 136, 134, 97, 0, 134]), (5, [2, 137, 11, 137, 20, 0, 0, 138, 139, 137, 32, 0, 137]), (6, [0, 3, 140, 4, 141, 7, 0, 142, 143, 8, 144, 145, 0]), (8, [146, 0, 0, 147, 148, 149, 146, 150, 0, 151, 152, 153, 154]), (10, [155, 155, 155, 5, 155, 0, 0, 155, 155, 155, 0, 156, 155]), (2, [157, 158, 0, 0, 0, 159, 157, 157, 160, 158, 6, 161, 158]), (4, [162, 163, 162, 163, 0, 0, 164, 165, 166, 163, 0, 167, 163]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (8, [146, 0, 0, 170, 148, 171, 146, 150, 0, 9, 152, 172, 173]), (3, [174, 175, 10, 0, 0, 0, 174, 174, 176, 175, 177, 178, 175]), (9, [179, 180, 0, 0, 181, 182, 183, 179, 184, 0, 185, 186, 180]), (6, [0, 12, 140, 13, 141, 16, 0, 142, 143, 17, 144, 145, 0]), (8, [146, 0, 0, 147, 148, 149, 146, 150, 0, 151, 152, 187, 154]), (10, [155, 155, 155, 14, 155, 0, 0, 155, 155, 155, 0, 156, 155]), (2, [157, 158, 0, 0, 0, 159, 157, 157, 160, 158, 15, 161, 158]), (4, [162, 163, 162, 163, 0, 0, 164, 165, 166, 163, 0, 167, 163]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (8, [146, 0, 0, 170, 148, 171, 146, 150, 0, 18, 152, 187, 173]), (3, [174, 175, 19, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 181, 182, 183, 179, 184, 0, 185, 189, 180]), (2, [190, 21, 0, 0, 0, 23, 190, 190, 191, 25, 192, 193, 31]), (6, [0, 22, 140, 158, 194, 195, 0, 142, 143, 196, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 200, 152, 187, 201]), (6, [0, 202, 140, 203, 141, 24, 0, 204, 205, 206, 144, 145, 0]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (6, [0, 26, 140, 158, 194, 195, 0, 142, 143, 27, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 151, 152, 187, 207]), (1, [208, 0, 0, 209, 210, 210, 28, 211, 212, 0, 210, 213, 214]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 29, 152, 187, 215]), (3, [174, 175, 30, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 216, 216, 183, 179, 184, 0, 216, 189, 180]), (6, [0, 217, 140, 158, 194, 195, 0, 218, 219, 196, 144, 145, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [220, 33, 220, 35, 0, 0, 220, 220, 221, 44, 0, 222, 51]), (6, [0, 34, 140, 162, 141, 223, 0, 142, 143, 224, 144, 145, 0]), (8, [146, 0, 0, 225, 148, 226, 146, 150, 0, 227, 152, 187, 228]), (2, [190, 36, 0, 0, 0, 229, 190, 190, 191, 38, 163, 193, 43]), (6, [0, 37, 140, 230, 230, 223, 0, 142, 143, 231, 144, 145, 0]), (8, [146, 0, 0, 232, 232, 226, 146, 150, 0, 233, 152, 187, 201]), (6, [0, 39, 140, 230, 230, 223, 0, 142, 143, 40, 144, 145, 0]), (8, [146, 0, 0, 232, 232, 226, 146, 150, 0, 151, 152, 187, 207]), (1, [208, 0, 0, 209, 209, 234, 41, 211, 212, 0, 234, 213, 214]), (8, [146, 0, 0, 232, 232, 226, 146, 150, 0, 42, 152, 187, 215]), (9, [179, 235, 0, 0, 236, 237, 183, 179, 238, 0, 237, 189, 235]), (6, [0, 239, 140, 230, 230, 223, 0, 240, 241, 231, 144, 145, 0]), (6, [0, 45, 140, 162, 141, 223, 0, 142, 143, 46, 144, 145, 0]), (8, [146, 0, 0, 225, 148, 226, 146, 150, 0, 151, 152, 187, 154]), (2, [190, 231, 0, 0, 0, 229, 190, 190, 191, 47, 163, 193, 231]), (1, [208, 0, 0, 209, 210, 234, 48, 211, 212, 0, 234, 213, 214]), (8, [146, 0, 0, 225, 198, 226, 146, 150, 0, 49, 152, 187, 215]), (3, [174, 175, 50, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 216, 242, 183, 179, 184, 0, 242, 189, 180]), (6, [0, 243, 140, 162, 141, 223, 0, 244, 245, 224, 144, 145, 0]), (5, [53, 137, 63, 137, 72, 0, 0, 138, 139, 137, 85, 0, 137]), (6, [0, 54, 140, 56, 141, 57, 0, 142, 143, 58, 144, 145, 0]), (8, [146, 0, 0, 147, 55, 149, 146, 150, 0, 151, 152, 153, 154]), (2, [246, 198, 0, 0, 0, 202, 246, 246, 247, 198, 248, 249, 198]), (2, [246, 158, 0, 0, 0, 203, 246, 246, 247, 158, 248, 250, 158]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (2, [246, 196, 0, 0, 0, 206, 246, 246, 247, 59, 248, 251, 196]), (1, [208, 0, 0, 252, 253, 253, 60, 211, 212, 0, 253, 253, 214]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 61, 152, 254, 215]), (3, [174, 175, 62, 0, 0, 0, 174, 174, 176, 175, 177, 178, 175]), (9, [179, 180, 0, 0, 255, 255, 183, 179, 184, 0, 255, 255, 180]), (6, [0, 64, 140, 65, 141, 66, 0, 142, 143, 67, 144, 145, 0])]
private def br_2 : List (Nat × List Nat) := [(8, [146, 0, 0, 147, 256, 149, 146, 150, 0, 151, 152, 187, 154]), (2, [246, 158, 0, 0, 0, 203, 246, 246, 247, 158, 248, 250, 158]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (2, [246, 196, 0, 0, 0, 206, 246, 246, 247, 68, 248, 251, 196]), (1, [208, 0, 0, 252, 253, 253, 69, 211, 212, 0, 253, 253, 214]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 70, 152, 187, 215]), (3, [174, 175, 71, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 255, 255, 183, 179, 184, 0, 255, 255, 180]), (2, [246, 73, 0, 0, 0, 75, 246, 246, 247, 77, 248, 193, 84]), (6, [0, 74, 140, 158, 194, 195, 0, 142, 143, 196, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 200, 152, 187, 201]), (6, [0, 202, 140, 203, 141, 76, 0, 204, 205, 206, 144, 145, 0]), (10, [168, 168, 168, 168, 168, 0, 0, 168, 168, 168, 0, 169, 168]), (1, [78, 0, 0, 252, 253, 253, 80, 211, 212, 0, 253, 253, 214]), (6, [0, 79, 208, 158, 194, 195, 0, 257, 258, 208, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 151, 152, 187, 207]), (6, [0, 259, 140, 158, 194, 195, 0, 260, 261, 81, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 82, 152, 187, 215]), (3, [174, 175, 83, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 255, 255, 183, 179, 184, 0, 255, 255, 180]), (6, [0, 217, 140, 158, 194, 195, 0, 218, 219, 196, 144, 145, 0]), (2, [246, 86, 0, 0, 0, 88, 246, 246, 247, 89, 248, 193, 96]), (6, [0, 87, 140, 158, 194, 195, 0, 142, 143, 196, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 200, 152, 187, 201]), (4, [220, 229, 220, 229, 0, 0, 220, 220, 262, 229, 0, 263, 229]), (1, [90, 0, 0, 252, 253, 253, 92, 211, 212, 0, 253, 253, 214]), (6, [0, 91, 208, 158, 194, 195, 0, 257, 258, 208, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 151, 152, 187, 207]), (6, [0, 259, 140, 158, 194, 195, 0, 260, 261, 93, 144, 145, 0]), (8, [146, 0, 0, 197, 198, 199, 146, 150, 0, 94, 152, 187, 215]), (3, [174, 175, 95, 0, 0, 0, 174, 174, 176, 175, 177, 188, 175]), (9, [179, 180, 0, 0, 255, 255, 183, 179, 184, 0, 255, 255, 180])]
private def br_3 : List (Nat × List Nat) := [(6, [0, 217, 140, 158, 194, 195, 0, 218, 219, 196, 144, 145, 0]), (3, [98, 175, 117, 0, 0, 0, 124, 264, 176, 175, 127, 130, 175]), (9, [99, 180, 0, 0, 255, 265, 114, 266, 184, 0, 265, 265, 180]), (6, [0, 100, 267, 268, 269, 270, 0, 271, 272, 109, 144, 273, 0]), (1, [101, 0, 0, 105, 274, 275, 276, 277, 278, 0, 275, 275, 279]), (12, [0, 0, 280, 281, 282, 283, 102, 284, 285, 286, 283, 283, 0]), (8, [146, 0, 0, 287, 103, 149, 146, 150, 0, 179, 104, 153, 154]), (2, [246, 198, 0, 0, 0, 202, 246, 246, 247, 198, 288, 289, 198]), (4, [290, 291, 290, 291, 0, 0, 290, 290, 292, 291, 0, 293, 291]), (12, [0, 0, 294, 295, 296, 297, 106, 298, 299, 300, 297, 297, 0]), (2, [246, 107, 0, 0, 0, 301, 246, 246, 247, 252, 108, 302, 303]), (8, [146, 0, 0, 287, 198, 199, 146, 150, 0, 179, 304, 254, 201]), (4, [290, 163, 290, 163, 0, 0, 290, 290, 166, 163, 0, 305, 163]), (1, [306, 0, 0, 307, 274, 275, 110, 277, 278, 0, 275, 275, 279]), (12, [0, 0, 280, 281, 282, 283, 111, 284, 285, 286, 283, 283, 0]), (2, [246, 196, 0, 0, 0, 206, 246, 246, 247, 112, 113, 251, 196]), (8, [146, 0, 0, 287, 198, 199, 146, 150, 0, 179, 304, 254, 215]), (4, [290, 163, 290, 163, 0, 0, 290, 290, 166, 163, 0, 308, 163]), (6, [0, 309, 310, 115, 269, 270, 0, 311, 312, 183, 144, 273, 0]), (2, [246, 158, 0, 0, 0, 203, 246, 246, 247, 158, 116, 250, 158]), (4, [290, 163, 290, 163, 0, 0, 290, 290, 166, 163, 0, 167, 163]), (9, [118, 180, 0, 0, 255, 265, 121, 266, 184, 0, 265, 265, 180]), (6, [0, 119, 313, 313, 269, 270, 0, 314, 315, 120, 144, 273, 0]), (8, [146, 0, 0, 147, 316, 317, 146, 150, 0, 179, 318, 319, 320]), (8, [146, 0, 0, 170, 316, 317, 146, 150, 0, 179, 318, 319, 321]), (6, [0, 309, 140, 122, 269, 270, 0, 311, 312, 183, 144, 273, 0]), (2, [246, 158, 0, 0, 0, 203, 246, 246, 247, 158, 123, 250, 158]), (4, [290, 163, 290, 163, 0, 0, 290, 290, 166, 163, 0, 167, 163]), (6, [0, 322, 140, 323, 141, 125, 0, 324, 325, 326, 144, 126, 0]), (4, [223, 223, 223, 223, 0, 0, 290, 223, 223, 223, 0, 327, 223]), (5, [145, 145, 145, 145, 145, 0, 0, 145, 145, 145, 145, 0, 145]), (6, [0, 328, 140, 329, 141, 128, 0, 330, 331, 332, 144, 129, 0])]
private def br_4 : List (Nat × List Nat) := [(4, [223, 223, 223, 223, 0, 0, 290, 223, 223, 223, 0, 327, 223]), (5, [145, 145, 145, 145, 145, 0, 0, 145, 145, 145, 145, 0, 145]), (10, [131, 333, 132, 333, 133, 0, 0, 334, 335, 333, 0, 333, 333]), (6, [0, 336, 337, 155, 338, 169, 0, 339, 340, 341, 144, 342, 0]), (6, [0, 336, 343, 155, 338, 169, 0, 339, 340, 341, 144, 342, 0]), (6, [0, 336, 343, 155, 344, 169, 0, 339, 340, 341, 144, 342, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1237, 6698), (1365, 6826), (1237, 6954), (1237, 4650), (1365, 4778), (1237, 4906), (1108, 7083), (1104, 7087), (1236, 6955), (1364, 6827), (1088, 7103), (2112, 6079), (321, 7742), (1110, 6569), (1489, 6702), (1118, 6561), (449, 7742), (1110, 7081), (1473, 6718), (110, 6529), (110, 4481), (104, 6039), (104, 8087), (197, 5658), (104, 4999), (229, 5658), (453, 5658), (2245, 5658), (104, 5015), (1221, 4634), (88, 8103), (1349, 4762)]
private def lf_1 : List (Nat × Nat) := [(1221, 4890), (104, 7063), (96, 6047), (96, 8095), (1620, 6569), (1628, 6561), (620, 6529), (620, 4481), (969, 7222), (245, 4618), (245, 4874), (1993, 6198), (2632, 5559), (961, 7230), (205, 4610), (1009, 4110), (993, 4110), (576, 7615), (205, 4866), (1985, 6206), (3009, 4110), (2497, 5694), (3017, 5174), (3009, 5182), (197, 5690), (453, 5690), (1221, 4666), (2245, 5690), (112, 4999), (96, 4999), (616, 4487), (489, 4614)]
private def lf_2 : List (Nat × Nat) := [(497, 4614), (481, 4614), (1001, 4102), (70, 4481), (1626, 6565), (1112, 7079), (1754, 6437), (1882, 6309), (1624, 6567), (582, 4481), (580, 4483), (709, 5178), (709, 5170), (837, 4226), (709, 4354), (580, 6531), (709, 4098), (580, 4481), (205, 5682), (618, 4485), (746, 4357), (874, 4229), (213, 5674), (469, 5674), (2261, 5674), (96, 5023), (616, 4503), (489, 4630), (481, 4638), (1001, 4118), (86, 4481), (229, 4634)]
private def lf_3 : List (Nat × Nat) := [(88, 4999), (600, 4487), (473, 4614), (985, 4102), (709, 5154), (221, 4610), (2001, 6190), (221, 5666), (221, 4866), (602, 4485), (730, 4357), (858, 4229), (205, 5666), (618, 4501), (746, 4373), (874, 4245), (197, 7738), (453, 7738), (1221, 6714), (2118, 5553), (104, 7047), (616, 6535), (709, 7226), (709, 7218), (2497, 4614), (205, 7730), (1489, 4654), (708, 4355), (836, 4227), (66, 8125), (194, 7997), (322, 7869)]
private def lf_4 : List (Nat × Nat) := [(229, 4890), (229, 6682), (373, 4746), (205, 7714), (333, 4738), (108, 4995), (104, 4995), (112, 5007), (96, 5007), (236, 4867), (364, 4739), (2112, 5007), (205, 7218), (205, 7202), (66, 7613), (333, 4226), (205, 4354), (205, 4098), (195, 7228), (195, 7224), (195, 7216), (195, 7200), (323, 7356), (195, 7484), (195, 7740), (457, 7734), (1094, 6577), (618, 6533), (213, 7722), (1473, 4638), (469, 7722), (618, 6549)]
private def lf_5 : List (Nat × Nat) := [(203, 7220), (707, 7224), (203, 7216), (203, 7200), (331, 7348), (203, 7476), (203, 7732), (1114, 6565), (106, 6533), (106, 4485), (1473, 4614), (106, 6549), (620, 4483), (628, 4491), (616, 6551), (578, 7613), (116, 5003), (706, 7485), (834, 7357), (76, 4995), (204, 4867), (332, 4739), (497, 4622), (481, 4622), (1473, 4622), (2497, 4622), (78, 4481), (588, 4481), (586, 7605), (72, 8119), (714, 7477), (842, 7349)]
private def lf_6 : List (Nat × Nat) := [(584, 7607), (96, 7071), (1610, 6581), (1096, 7095), (1738, 6453), (1866, 6325), (1608, 6583), (245, 7690), (373, 7818), (245, 7946), (618, 5525), (116, 8075), (112, 8079), (746, 5397), (874, 5269), (616, 5527), (2112, 6047), (116, 7051), (112, 7055)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 134 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 134
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 2 (extend g_s1 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 11 (extend g_s1 5 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 21 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 23 (extend g_s2 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 25 (extend g_s2 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 31 (extend g_s2 2 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 197) (b := 5690) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 23 _ sub' cert_3
  · exact good_sound (a := 197) (b := 5690) sub' (by decide)
  · exact good_sound (a := 197) (b := 5690) sub' (by decide)
  · exact good_sound (a := 453) (b := 5690) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_4
  · exact good_sound (a := 1221) (b := 4666) sub' (by decide)
  · exact good_sound (a := 2245) (b := 5690) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_5

private def g_s3 : Graph := extend g_s1 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 33 (extend g_s3 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 35 (extend g_s3 4 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_s4 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 46 (extend g_s4 6 9) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 45 _ sub' cert_8
  · exact good_sound (a := 1108) (b := 7083) sub' (by decide)
  · exact good_sound (a := 104) (b := 5015) sub' (by decide)
  · exact good_sound (a := 1104) (b := 7087) sub' (by decide)
  · exact good_sound (a := 96) (b := 5023) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1236) (b := 6955) sub' (by decide)
  · exact good_sound (a := 1364) (b := 6827) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_9
  · exact good_sound (a := 1088) (b := 7103) sub' (by decide)
  · exact good_sound (a := 2112) (b := 6079) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 51 (extend g_s3 4 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 213) (b := 5674) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_6
  · exact good_sound (a := 213) (b := 5674) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 213) (b := 5674) sub' (by decide)
  · exact good_sound (a := 213) (b := 5674) sub' (by decide)
  · exact good_sound (a := 469) (b := 5674) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2261) (b := 5674) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_10

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 2 _ sub' cert_0
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact sound deg 5 11 _ sub' cert_1
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1365) (b := 4778) sub' (by decide)
  · exact good_sound (a := 1237) (b := 4906) sub' (by decide)
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)

private def g_s5 : Graph := extend g_0 11 4

private def g_s6 : Graph := extend g_s5 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 54 (extend g_s6 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 56 (extend g_s6 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 57 (extend g_s6 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 58 (extend g_s6 6 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 54 _ sub' cert_11
  · exact good_sound (a := 1108) (b := 7083) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_12
  · exact good_sound (a := 1104) (b := 7087) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_13
  · exact absurd rfl hne
  · exact good_sound (a := 1236) (b := 6955) sub' (by decide)
  · exact good_sound (a := 1364) (b := 6827) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_14
  · exact good_sound (a := 1088) (b := 7103) sub' (by decide)
  · exact good_sound (a := 2112) (b := 6079) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s7 : Graph := extend g_s5 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 64 (extend g_s7 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 65 (extend g_s7 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 66 (extend g_s7 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 67 (extend g_s7 6 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 64 _ sub' cert_15
  · exact good_sound (a := 1108) (b := 7083) sub' (by decide)
  · exact sound deg 2 65 _ sub' cert_16
  · exact good_sound (a := 1104) (b := 7087) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_17
  · exact absurd rfl hne
  · exact good_sound (a := 1236) (b := 6955) sub' (by decide)
  · exact good_sound (a := 1364) (b := 6827) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_18
  · exact good_sound (a := 1088) (b := 7103) sub' (by decide)
  · exact good_sound (a := 2112) (b := 6079) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s8 : Graph := extend g_s5 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 73 (extend g_s8 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 75 (extend g_s8 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 77 (extend g_s8 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 84 (extend g_s8 2 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact sound deg 3 73 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 75 _ sub' cert_20
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact good_sound (a := 453) (b := 7738) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_21
  · exact good_sound (a := 1221) (b := 6714) sub' (by decide)
  · exact good_sound (a := 2245) (b := 5690) sub' (by decide)
  · exact sound deg 2 84 _ sub' cert_22

private def g_s9 : Graph := extend g_s5 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 86 (extend g_s9 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 88 (extend g_s9 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 89 (extend g_s9 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 96 (extend g_s9 2 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact sound deg 3 86 _ sub' cert_23
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 88 _ sub' cert_24
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact good_sound (a := 197) (b := 7738) sub' (by decide)
  · exact good_sound (a := 453) (b := 7738) sub' (by decide)
  · exact sound deg 6 89 _ sub' cert_25
  · exact good_sound (a := 1221) (b := 6714) sub' (by decide)
  · exact good_sound (a := 2245) (b := 5690) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_26

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1365) (b := 4778) sub' (by decide)
  · exact good_sound (a := 1237) (b := 4906) sub' (by decide)
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 1237) (b := 4650) sub' (by decide)

private def g_s10 : Graph := extend g_0 11 10

private def g_s11 : Graph := extend g_s10 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 6 99 (extend g_s11 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 4 114 (extend g_s11 9 6) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 99 _ sub' cert_27
  · exact good_sound (a := 205) (b := 4610) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 205) (b := 7730) sub' (by decide)
  · exact good_sound (a := 205) (b := 7714) sub' (by decide)
  · exact sound deg 4 114 _ sub' cert_28
  · exact good_sound (a := 333) (b := 4738) sub' (by decide)
  · exact good_sound (a := 205) (b := 4866) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 205) (b := 7714) sub' (by decide)
  · exact good_sound (a := 205) (b := 7714) sub' (by decide)
  · exact good_sound (a := 205) (b := 4610) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 5 117 (extend g_s10 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 124 (extend g_s10 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 127 (extend g_s10 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 130 (extend g_s10 3 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_11 deg sub'
  · exact good_sound (a := 245) (b := 4618) sub' (by decide)
  · exact sound deg 5 117 _ sub' cert_29
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 124 _ sub' cert_30
  · exact good_sound (a := 373) (b := 4746) sub' (by decide)
  · exact good_sound (a := 245) (b := 4874) sub' (by decide)
  · exact good_sound (a := 245) (b := 4618) sub' (by decide)
  · exact sound deg 3 127 _ sub' cert_31
  · exact sound deg 3 130 _ sub' cert_32
  · exact good_sound (a := 245) (b := 4618) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1237) (b := 6698) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1237) (b := 6698) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1237) (b := 6698) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1365) (b := 6826) sub' (by decide)
  · exact good_sound (a := 1237) (b := 6954) sub' (by decide)
  · exact good_sound (a := 1237) (b := 6698) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1237) (b := 6698) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29834

theorem PEqualNP.Outside.L_lib_29834 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29834.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
