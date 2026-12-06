import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30370

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [3, 8], [1, 3], [4, 10], [5, 11], [6, 7], [0, 7], [0, 12], [3, 9], [3, 4], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 0, 1, 123, 11, 124, 13, 125, 126, 14, 127, 122]), (6, [0, 128, 128, 2, 128, 5, 0, 0, 128, 128, 8, 128, 129]), (9, [130, 130, 131, 0, 0, 132, 3, 133, 130, 0, 134, 4, 135]), (11, [136, 136, 137, 137, 137, 0, 0, 138, 136, 136, 137, 0, 139]), (4, [140, 140, 141, 141, 0, 0, 142, 143, 140, 140, 141, 0, 144]), (9, [130, 130, 131, 0, 0, 145, 6, 133, 130, 0, 146, 7, 135]), (11, [136, 136, 137, 137, 137, 0, 0, 138, 136, 136, 137, 0, 139]), (4, [140, 140, 141, 141, 0, 0, 147, 143, 140, 140, 141, 0, 144]), (9, [130, 130, 131, 0, 0, 132, 9, 133, 130, 0, 146, 10, 135]), (11, [136, 136, 137, 137, 137, 0, 0, 138, 136, 136, 137, 0, 139]), (4, [140, 140, 141, 141, 0, 0, 142, 143, 140, 140, 141, 0, 144]), (6, [0, 148, 148, 148, 148, 12, 0, 0, 148, 148, 148, 148, 149]), (11, [136, 136, 150, 150, 136, 0, 0, 138, 136, 136, 150, 0, 139]), (6, [0, 151, 151, 151, 151, 151, 0, 0, 151, 151, 151, 151, 152]), (11, [15, 153, 153, 153, 153, 0, 0, 154, 153, 153, 16, 0, 155]), (6, [0, 156, 136, 136, 156, 136, 0, 0, 156, 156, 136, 156, 157]), (6, [0, 156, 156, 156, 156, 17, 0, 0, 156, 156, 24, 156, 157]), (3, [18, 158, 159, 0, 0, 160, 160, 161, 158, 158, 0, 23, 162]), (4, [140, 140, 163, 163, 0, 0, 19, 143, 140, 140, 21, 0, 144]), (9, [130, 130, 164, 0, 0, 165, 137, 133, 130, 0, 20, 166, 135]), (10, [167, 168, 169, 169, 0, 0, 170, 171, 168, 168, 0, 172, 173]), (9, [130, 130, 174, 0, 0, 165, 137, 133, 130, 0, 22, 141, 135]), (10, [167, 168, 175, 175, 0, 0, 170, 171, 168, 168, 0, 176, 173]), (4, [177, 177, 163, 163, 0, 0, 178, 179, 177, 177, 180, 0, 181]), (4, [140, 140, 163, 163, 0, 0, 25, 143, 140, 140, 75, 0, 144]), (3, [26, 182, 183, 0, 0, 184, 185, 186, 182, 182, 0, 178, 187]), (9, [130, 130, 164, 0, 0, 165, 137, 133, 130, 0, 27, 142, 135]), (8, [188, 188, 189, 0, 28, 190, 191, 192, 0, 0, 52, 193, 194]), (1, [195, 0, 196, 0, 29, 197, 198, 199, 0, 37, 45, 200, 201]), (12, [0, 0, 202, 202, 30, 202, 34, 202, 203, 204, 202, 205, 0]), (2, [31, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (5, [209, 209, 210, 210, 32, 0, 0, 0, 211, 212, 210, 213, 33])]
private def br_1 : List (Nat × List Nat) := [(10, [167, 214, 215, 215, 0, 0, 216, 217, 218, 219, 0, 220, 221]), (7, [0, 222, 223, 223, 224, 223, 224, 0, 225, 226, 223, 227, 0]), (2, [35, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (10, [167, 214, 228, 228, 0, 0, 229, 36, 230, 231, 0, 232, 233]), (5, [234, 234, 210, 210, 234, 0, 0, 0, 211, 212, 210, 213, 235]), (12, [0, 0, 236, 236, 38, 236, 42, 236, 237, 238, 236, 239, 0]), (2, [39, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (5, [209, 209, 240, 240, 40, 0, 0, 0, 209, 241, 240, 242, 41]), (10, [167, 214, 243, 243, 0, 0, 244, 217, 214, 245, 0, 246, 221]), (7, [0, 222, 247, 247, 224, 247, 224, 0, 248, 249, 247, 250, 0]), (2, [43, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (10, [167, 214, 251, 251, 0, 0, 252, 44, 214, 253, 0, 254, 255]), (5, [256, 256, 240, 240, 256, 0, 0, 0, 256, 241, 240, 242, 235]), (2, [46, 0, 0, 0, 257, 257, 257, 50, 258, 259, 257, 257, 51]), (5, [260, 47, 240, 240, 48, 0, 0, 0, 261, 241, 240, 242, 49]), (12, [0, 0, 236, 236, 209, 236, 209, 236, 262, 238, 236, 239, 0]), (10, [167, 263, 243, 243, 0, 0, 244, 217, 264, 245, 0, 246, 221]), (7, [0, 222, 247, 247, 224, 247, 224, 0, 265, 249, 247, 250, 0]), (12, [0, 0, 266, 236, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 236, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (1, [195, 0, 196, 0, 53, 197, 198, 199, 0, 61, 68, 200, 201]), (12, [0, 0, 202, 202, 54, 202, 58, 202, 203, 204, 202, 205, 0]), (2, [55, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (5, [209, 209, 210, 210, 56, 0, 0, 0, 211, 212, 210, 213, 57]), (10, [167, 268, 215, 215, 0, 0, 216, 217, 218, 219, 0, 220, 221]), (7, [0, 222, 223, 223, 224, 223, 224, 0, 225, 226, 223, 227, 0]), (2, [59, 0, 0, 0, 206, 206, 206, 206, 207, 208, 206, 206, 206]), (10, [167, 268, 228, 228, 0, 0, 229, 60, 230, 231, 0, 232, 233]), (5, [234, 234, 210, 210, 234, 0, 0, 0, 211, 212, 210, 213, 235]), (2, [62, 0, 0, 0, 257, 257, 257, 66, 258, 259, 257, 257, 67]), (5, [260, 63, 269, 269, 64, 0, 0, 0, 270, 271, 269, 272, 65]), (12, [0, 0, 273, 273, 209, 273, 209, 273, 237, 274, 273, 275, 0])]
private def br_2 : List (Nat × List Nat) := [(10, [167, 276, 277, 277, 0, 0, 278, 217, 276, 264, 0, 279, 221]), (7, [0, 222, 280, 280, 224, 280, 224, 0, 248, 281, 280, 282, 0]), (12, [0, 0, 266, 273, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 273, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (2, [69, 0, 0, 0, 257, 257, 257, 73, 258, 259, 257, 257, 74]), (5, [260, 70, 269, 269, 71, 0, 0, 0, 283, 271, 269, 272, 72]), (12, [0, 0, 273, 273, 209, 273, 209, 273, 262, 274, 273, 275, 0]), (10, [167, 263, 277, 277, 0, 0, 278, 217, 276, 264, 0, 279, 221]), (7, [0, 222, 280, 280, 224, 280, 224, 0, 265, 281, 280, 282, 0]), (12, [0, 0, 266, 273, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 273, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (3, [76, 284, 285, 0, 0, 286, 287, 288, 284, 284, 0, 289, 290]), (9, [130, 130, 174, 0, 0, 165, 137, 133, 130, 0, 77, 141, 135]), (8, [188, 188, 291, 0, 78, 190, 191, 192, 0, 0, 100, 292, 194]), (1, [195, 0, 293, 0, 79, 197, 198, 199, 0, 86, 93, 294, 201]), (2, [80, 0, 0, 0, 257, 257, 257, 84, 258, 259, 257, 257, 85]), (10, [167, 81, 295, 295, 0, 0, 229, 82, 296, 297, 0, 298, 83]), (12, [0, 0, 299, 299, 214, 299, 214, 299, 300, 301, 299, 214, 0]), (5, [260, 302, 303, 303, 217, 0, 0, 0, 304, 305, 303, 217, 235]), (7, [0, 306, 307, 307, 308, 307, 308, 0, 309, 310, 307, 308, 0]), (12, [0, 0, 266, 299, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 299, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (2, [87, 0, 0, 0, 257, 257, 257, 91, 258, 259, 257, 257, 92]), (10, [167, 88, 311, 311, 0, 0, 252, 89, 312, 313, 0, 314, 90]), (12, [0, 0, 315, 315, 214, 315, 214, 315, 316, 317, 315, 214, 0]), (5, [260, 302, 318, 318, 217, 0, 0, 0, 319, 320, 318, 217, 235]), (7, [0, 306, 321, 321, 308, 321, 308, 0, 322, 323, 321, 308, 0]), (12, [0, 0, 266, 315, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 315, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (2, [94, 0, 0, 0, 257, 257, 257, 98, 258, 259, 257, 257, 99]), (10, [167, 95, 311, 311, 0, 0, 252, 96, 324, 313, 0, 314, 97]), (12, [0, 0, 325, 325, 325, 325, 325, 325, 326, 327, 315, 325, 0])]
private def br_3 : List (Nat × List Nat) := [(5, [260, 302, 318, 318, 217, 0, 0, 0, 328, 320, 318, 217, 235]), (7, [0, 306, 321, 321, 308, 321, 308, 0, 329, 323, 321, 308, 0]), (12, [0, 0, 266, 315, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 315, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (1, [195, 0, 293, 0, 101, 197, 198, 199, 0, 108, 115, 294, 201]), (2, [102, 0, 0, 0, 257, 257, 257, 106, 258, 259, 257, 257, 107]), (10, [167, 103, 295, 295, 0, 0, 229, 104, 296, 297, 0, 298, 105]), (12, [0, 0, 299, 299, 268, 299, 268, 299, 300, 301, 299, 268, 0]), (5, [260, 302, 303, 303, 217, 0, 0, 0, 304, 305, 303, 217, 235]), (7, [0, 306, 307, 307, 308, 307, 308, 0, 309, 310, 307, 308, 0]), (12, [0, 0, 266, 299, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 299, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (2, [109, 0, 0, 0, 257, 257, 257, 113, 258, 259, 257, 257, 114]), (10, [167, 110, 175, 175, 0, 0, 330, 111, 312, 331, 0, 176, 112]), (12, [0, 0, 268, 268, 268, 268, 268, 268, 316, 332, 333, 268, 0]), (5, [260, 302, 334, 334, 217, 0, 0, 0, 319, 335, 334, 217, 235]), (7, [0, 306, 336, 336, 308, 336, 308, 0, 322, 337, 336, 308, 0]), (12, [0, 0, 266, 333, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 333, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (2, [116, 0, 0, 0, 257, 257, 257, 120, 258, 259, 257, 257, 121]), (10, [167, 117, 175, 175, 0, 0, 330, 118, 338, 331, 0, 176, 119]), (12, [0, 0, 325, 325, 325, 325, 325, 325, 326, 327, 333, 325, 0]), (5, [260, 302, 334, 334, 217, 0, 0, 0, 328, 335, 334, 217, 235]), (7, [0, 306, 336, 336, 308, 336, 308, 0, 329, 337, 336, 308, 0]), (12, [0, 0, 266, 333, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (12, [0, 0, 267, 333, 206, 206, 206, 266, 207, 208, 206, 206, 0]), (7, [0, 339, 339, 339, 339, 339, 339, 0, 339, 339, 339, 339, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2129, 6062), (65, 8126), (2897, 5294), (2641, 5550), (2113, 6078), (1193, 2902), (1193, 6998), (771, 3196), (121, 774), (931, 3164), (899, 3196), (1955, 2140), (4867, 3196), (2835, 1132), (835, 3100), (2963, 1132), (6931, 1132), (787, 1132), (2883, 1052), (2979, 1116), (915, 1132), (4883, 1132), (2137, 5030), (2137, 6054), (89, 7078), (161, 3934), (161, 8030), (97, 3870), (129, 3966), (129, 8062), (1121, 2846), (1121, 7070)]
private def lf_1 : List (Nat × Nat) := [(1121, 6942), (1185, 2910), (1185, 7006), (3089, 782), (883, 12), (3859, 108), (3089, 5006), (3089, 4878), (1121, 798), (1105, 774), (867, 3100), (1105, 7078), (1025, 7166), (1795, 2172), (851, 1036), (1089, 7102), (1923, 2172), (851, 3084), (5891, 2172), (1041, 774), (883, 1036), (883, 3084), (787, 3180), (1105, 7086), (915, 3180), (1811, 2156), (4883, 3180), (1105, 782), (851, 12), (1105, 5038), (3089, 5070), (1105, 5006)]
private def lf_2 : List (Nat × Nat) := [(1105, 4878), (259, 3196), (1105, 262), (355, 3100), (323, 3100), (387, 3196), (2467, 1116), (4355, 3196), (3, 3196), (1105, 6), (99, 3100), (67, 3100), (131, 3196), (2211, 1116), (4099, 3196), (83, 5292), (83, 6060), (83, 5804), (83, 7340), (11, 7412), (11, 8180), (11, 7924), (1827, 6364), (83, 1068), (83, 1836), (83, 1580), (83, 3116), (1795, 6396), (51, 1036), (51, 1100), (1923, 2108), (51, 1804)]
private def lf_3 : List (Nat × Nat) := [(51, 1548), (51, 3148), (5891, 2108), (5153, 3038), (83, 1196), (5923, 2268), (83, 1964), (83, 1708), (83, 3244), (83, 1036), (179, 1100), (83, 1804), (83, 1548), (83, 3084), (179, 5196), (51, 5324), (1153, 6974), (339, 5292), (595, 5548), (339, 5804), (339, 7340), (339, 1068), (339, 1580), (339, 3116), (307, 1036), (307, 1100), (307, 1548), (307, 3148), (339, 1196), (595, 1452), (339, 1708), (339, 3244)]
private def lf_4 : List (Nat × Nat) := [(339, 1036), (435, 1100), (339, 1548), (339, 3084), (435, 5196), (307, 5324), (11, 3188), (11, 3956), (11, 3700), (1057, 7134), (1825, 6366), (1059, 7132), (1027, 2108), (1795, 2108), (5155, 3036), (11, 4228), (11, 4100), (1283, 6396), (851, 1068), (595, 1324), (1569, 6622), (851, 3116), (851, 5292), (1315, 6876), (851, 7340), (1283, 2108), (819, 1036), (819, 1100), (819, 3148), (851, 1196), (5411, 2780), (851, 3244)]
private def lf_5 : List (Nat × Nat) := [(1313, 6366), (1041, 782), (1811, 12), (1041, 5102), (1041, 5070), (1041, 5006), (1041, 7150), (1041, 4878), (1041, 262), (2371, 1052), (1041, 6), (2115, 1052), (115, 1036), (115, 1804), (115, 1548), (115, 3084), (2131, 5292), (2131, 6060), (2131, 5804), (1153, 2878), (2131, 1068), (2131, 1836), (2131, 1580), (5121, 3070), (2131, 1196), (5891, 2300), (2131, 1964), (2131, 1708), (371, 1036), (627, 1292), (371, 1548), (371, 3084)]
private def lf_6 : List (Nat × Nat) := [(2387, 5292), (1539, 6652), (2387, 5804), (2387, 1068), (2643, 1324), (2387, 1580), (2387, 1196), (2643, 1452), (2387, 1708), (1793, 6398), (1027, 6396), (1027, 7164), (1027, 6908), (1155, 2876), (5123, 3068), (947, 1100), (1537, 6654), (1283, 6908), (2899, 5292), (2899, 1068), (1411, 2620), (2899, 1196), (5379, 2812), (1281, 6398), (4097, 4094)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 123 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 123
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 11 (extend g_0 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_0 0 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 0 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 15 (extend g_s1 11 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 17 (extend g_s2 6 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 6 10

private def g_s4 : Graph := extend g_s3 4 6

private def g_s5 : Graph := extend g_s4 3 0

private def g_s6 : Graph := extend g_s5 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 28 (extend g_s6 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 52 (extend g_s6 8 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 259) (b := 3196) sub' (by decide)
  · exact good_sound (a := 259) (b := 3196) sub' (by decide)
  · exact good_sound (a := 1105) (b := 262) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_5
  · exact good_sound (a := 355) (b := 3100) sub' (by decide)
  · exact good_sound (a := 323) (b := 3100) sub' (by decide)
  · exact good_sound (a := 387) (b := 3196) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 52 _ sub' cert_6
  · exact good_sound (a := 2467) (b := 1116) sub' (by decide)
  · exact good_sound (a := 4355) (b := 3196) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact good_sound (a := 1105) (b := 774) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 867) (b := 3100) sub' (by decide)
  · exact good_sound (a := 835) (b := 3100) sub' (by decide)
  · exact good_sound (a := 899) (b := 3196) sub' (by decide)
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'
  · exact good_sound (a := 2979) (b := 1116) sub' (by decide)
  · exact good_sound (a := 4867) (b := 3196) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 1105) (b := 782) sub' (by decide)
  · exact good_sound (a := 851) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1105) (b := 5038) sub' (by decide)
  · exact good_sound (a := 3089) (b := 5070) sub' (by decide)
  · exact good_sound (a := 1105) (b := 5006) sub' (by decide)
  · exact good_sound (a := 1105) (b := 782) sub' (by decide)
  · exact good_sound (a := 1105) (b := 782) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1105) (b := 7086) sub' (by decide)
  · exact good_sound (a := 1105) (b := 4878) sub' (by decide)

private def g_s7 : Graph := extend g_s3 4 10

private def g_s8 : Graph := extend g_s7 3 0

private def g_s9 : Graph := extend g_s8 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 78 (extend g_s9 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 100 (extend g_s9 8 10) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 259) (b := 3196) sub' (by decide)
  · exact good_sound (a := 259) (b := 3196) sub' (by decide)
  · exact good_sound (a := 1041) (b := 262) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 78 _ sub' cert_7
  · exact good_sound (a := 355) (b := 3100) sub' (by decide)
  · exact good_sound (a := 323) (b := 3100) sub' (by decide)
  · exact good_sound (a := 387) (b := 3196) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 100 _ sub' cert_8
  · exact good_sound (a := 2371) (b := 1052) sub' (by decide)
  · exact good_sound (a := 4355) (b := 3196) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact good_sound (a := 1041) (b := 774) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 867) (b := 3100) sub' (by decide)
  · exact good_sound (a := 835) (b := 3100) sub' (by decide)
  · exact good_sound (a := 899) (b := 3196) sub' (by decide)
  · exact good_sound (a := 771) (b := 3196) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact good_sound (a := 2883) (b := 1052) sub' (by decide)
  · exact good_sound (a := 4867) (b := 3196) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 1041) (b := 782) sub' (by decide)
  · exact good_sound (a := 1811) (b := 12) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1041) (b := 5102) sub' (by decide)
  · exact good_sound (a := 1041) (b := 5070) sub' (by decide)
  · exact good_sound (a := 1041) (b := 5006) sub' (by decide)
  · exact good_sound (a := 1041) (b := 782) sub' (by decide)
  · exact good_sound (a := 1041) (b := 782) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1041) (b := 7150) sub' (by decide)
  · exact good_sound (a := 1041) (b := 4878) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 787) (b := 1132) sub' (by decide)
  · exact good_sound (a := 787) (b := 1132) sub' (by decide)
  · exact good_sound (a := 1121) (b := 798) sub' (by decide)
  · exact good_sound (a := 1121) (b := 798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 915) (b := 1132) sub' (by decide)
  · exact good_sound (a := 787) (b := 1132) sub' (by decide)
  · exact good_sound (a := 787) (b := 1132) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 4883) (b := 1132) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact sound deg 5 17 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1185) (b := 2910) sub' (by decide)
  · exact good_sound (a := 1185) (b := 7006) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 15 _ sub' cert_3
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1121) (b := 7070) sub' (by decide)
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact good_sound (a := 1121) (b := 2846) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1121) (b := 6942) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 122 (extend g_0 0 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 2129) (b := 6062) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_1
  · exact good_sound (a := 65) (b := 8126) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 2897) (b := 5294) sub' (by decide)
  · exact good_sound (a := 2641) (b := 5550) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2113) (b := 6078) sub' (by decide)
  · exact sound deg 2 122 _ sub' cert_9

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30370

theorem PEqualNP.Outside.L_lib_30370 : let N : List (List ℕ) := [[1, 2], [3, 8], [1, 3], [4, 10], [5, 11], [6, 7], [0, 7], [0, 12], [3, 9], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30370.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
