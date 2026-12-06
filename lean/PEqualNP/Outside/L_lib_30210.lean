import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30210

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 12], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [115, 1, 0, 0, 2, 116, 24, 117, 118, 30, 0, 31, 82, 119]), (8, [120, 0, 0, 120, 120, 120, 120, 120, 0, 121, 120, 120, 120, 120]), (12, [122, 3, 123, 4, 124, 0, 0, 125, 126, 23, 124, 124, 0, 127]), (6, [0, 0, 128, 129, 130, 129, 0, 131, 132, 133, 130, 130, 130, 129]), (8, [134, 0, 0, 134, 5, 134, 10, 134, 0, 135, 134, 21, 22, 134]), (3, [6, 136, 137, 0, 0, 0, 138, 7, 8, 139, 140, 141, 142, 9]), (13, [0, 143, 144, 144, 145, 145, 0, 146, 147, 148, 145, 145, 145, 0]), (0, [0, 0, 149, 150, 151, 151, 151, 0, 152, 153, 151, 151, 151, 151]), (7, [154, 0, 155, 156, 154, 154, 154, 0, 0, 157, 154, 154, 154, 154]), (5, [158, 159, 160, 160, 161, 0, 0, 162, 163, 164, 161, 161, 161, 0]), (11, [165, 166, 167, 11, 168, 0, 16, 169, 170, 171, 168, 0, 0, 172]), (3, [12, 136, 137, 0, 0, 0, 173, 13, 14, 139, 140, 174, 142, 15]), (13, [0, 143, 144, 144, 145, 145, 0, 175, 176, 148, 145, 145, 145, 0]), (0, [0, 0, 149, 150, 151, 151, 151, 0, 152, 153, 151, 151, 151, 151]), (6, [0, 0, 177, 178, 179, 179, 0, 180, 181, 182, 179, 179, 179, 179]), (5, [183, 159, 160, 160, 161, 0, 0, 184, 185, 164, 161, 161, 161, 0]), (3, [17, 136, 137, 0, 0, 0, 173, 18, 19, 139, 140, 141, 142, 20]), (13, [0, 143, 144, 144, 145, 145, 0, 175, 176, 148, 145, 145, 145, 0]), (0, [0, 0, 149, 186, 151, 151, 151, 0, 152, 187, 151, 151, 151, 151]), (6, [0, 0, 177, 178, 179, 179, 0, 180, 181, 182, 179, 179, 179, 179]), (5, [183, 159, 160, 160, 161, 0, 0, 184, 185, 164, 161, 161, 188, 0]), (3, [189, 136, 137, 0, 0, 0, 138, 190, 191, 139, 140, 192, 142, 193]), (3, [194, 136, 137, 0, 0, 0, 138, 195, 196, 139, 140, 192, 197, 198]), (1, [199, 0, 0, 199, 200, 199, 200, 199, 199, 0, 200, 200, 200, 199]), (8, [201, 0, 0, 201, 201, 201, 25, 201, 0, 202, 201, 201, 201, 201]), (7, [203, 0, 26, 203, 203, 203, 28, 0, 0, 204, 203, 203, 203, 203]), (13, [0, 143, 144, 144, 205, 144, 0, 27, 206, 148, 205, 205, 205, 0]), (0, [0, 0, 207, 208, 209, 208, 209, 0, 210, 211, 209, 209, 209, 208]), (13, [0, 143, 144, 144, 205, 144, 0, 29, 212, 148, 205, 205, 205, 0]), (0, [0, 0, 207, 208, 213, 208, 213, 0, 214, 211, 213, 213, 213, 208]), (1, [215, 0, 0, 215, 215, 215, 215, 215, 215, 0, 215, 215, 215, 215]), (8, [216, 0, 0, 216, 216, 216, 32, 216, 0, 217, 216, 49, 77, 216])]
private def br_1 : List (Nat × List Nat) := [(12, [218, 219, 220, 33, 124, 0, 0, 221, 222, 223, 124, 124, 0, 224]), (11, [225, 226, 227, 34, 168, 0, 39, 228, 229, 230, 168, 0, 0, 231]), (3, [35, 136, 137, 0, 0, 0, 232, 36, 37, 139, 233, 174, 142, 38]), (13, [0, 143, 144, 144, 145, 145, 0, 234, 235, 148, 145, 145, 145, 0]), (0, [0, 0, 236, 237, 151, 151, 151, 0, 152, 238, 151, 151, 151, 151]), (6, [0, 0, 239, 240, 179, 179, 0, 180, 181, 241, 179, 179, 179, 179]), (5, [242, 159, 160, 160, 161, 0, 0, 243, 244, 164, 161, 161, 161, 0]), (7, [245, 0, 40, 245, 245, 245, 43, 0, 0, 246, 245, 46, 247, 245]), (13, [0, 143, 144, 144, 248, 144, 0, 41, 249, 148, 248, 42, 250, 0]), (0, [0, 0, 251, 252, 209, 252, 209, 0, 210, 253, 209, 209, 209, 252]), (3, [145, 136, 137, 0, 0, 0, 254, 255, 256, 139, 257, 141, 142, 258]), (13, [0, 143, 144, 144, 248, 144, 0, 44, 212, 148, 248, 45, 250, 0]), (0, [0, 0, 251, 252, 213, 252, 213, 0, 214, 253, 213, 213, 213, 252]), (3, [145, 136, 137, 0, 0, 0, 254, 259, 154, 139, 257, 141, 142, 258]), (13, [0, 143, 144, 144, 248, 144, 0, 47, 212, 148, 248, 48, 250, 0]), (0, [0, 0, 251, 252, 213, 252, 213, 0, 214, 253, 213, 213, 213, 252]), (3, [145, 136, 137, 0, 0, 0, 260, 259, 154, 139, 257, 141, 142, 258]), (12, [261, 50, 220, 51, 124, 0, 0, 262, 263, 76, 124, 124, 0, 264]), (6, [0, 0, 265, 266, 130, 266, 0, 180, 181, 267, 130, 130, 130, 266]), (7, [268, 0, 52, 268, 268, 268, 59, 0, 0, 269, 268, 67, 74, 268]), (13, [0, 143, 144, 144, 270, 144, 0, 53, 271, 148, 270, 54, 57, 0]), (0, [0, 0, 272, 237, 209, 237, 209, 0, 210, 238, 209, 209, 209, 237]), (3, [145, 136, 137, 0, 0, 0, 138, 255, 256, 139, 257, 55, 142, 56]), (9, [273, 274, 0, 0, 274, 273, 274, 273, 275, 0, 274, 274, 274, 273]), (5, [158, 159, 160, 160, 161, 0, 0, 162, 163, 164, 161, 161, 161, 0]), (3, [145, 136, 137, 0, 0, 0, 138, 255, 256, 139, 233, 58, 142, 276]), (9, [273, 274, 0, 0, 274, 273, 274, 273, 275, 0, 274, 274, 274, 273]), (11, [277, 278, 227, 60, 168, 0, 64, 279, 280, 281, 168, 0, 0, 282]), (3, [61, 136, 137, 0, 0, 0, 138, 62, 154, 139, 233, 283, 142, 63]), (13, [0, 143, 144, 144, 145, 145, 0, 146, 147, 148, 145, 145, 145, 0]), (0, [0, 0, 236, 237, 151, 151, 151, 0, 152, 238, 151, 151, 151, 151]), (5, [158, 159, 160, 160, 161, 0, 0, 162, 284, 164, 161, 161, 161, 0])]
private def br_2 : List (Nat × List Nat) := [(13, [0, 143, 144, 144, 248, 144, 0, 65, 212, 148, 248, 66, 250, 0]), (0, [0, 0, 251, 252, 213, 252, 213, 0, 214, 253, 213, 213, 213, 252]), (3, [145, 136, 137, 0, 0, 0, 138, 259, 154, 139, 257, 285, 142, 286]), (13, [0, 143, 144, 144, 270, 144, 0, 68, 212, 148, 270, 69, 72, 0]), (0, [0, 0, 272, 237, 213, 237, 213, 0, 214, 238, 213, 213, 213, 237]), (3, [145, 136, 137, 0, 0, 0, 138, 259, 154, 139, 257, 70, 142, 71]), (9, [273, 287, 0, 0, 287, 273, 287, 273, 273, 0, 287, 287, 287, 273]), (5, [158, 159, 160, 160, 161, 0, 0, 162, 284, 164, 161, 161, 161, 0]), (3, [145, 136, 137, 0, 0, 0, 138, 259, 154, 139, 233, 73, 142, 276]), (9, [273, 287, 0, 0, 287, 273, 287, 273, 273, 0, 287, 287, 287, 273]), (3, [288, 136, 137, 0, 0, 0, 138, 289, 154, 139, 233, 75, 142, 290]), (9, [273, 287, 0, 0, 287, 273, 287, 273, 273, 0, 287, 287, 287, 273]), (1, [291, 0, 0, 291, 200, 291, 200, 291, 291, 0, 200, 200, 200, 291]), (11, [225, 292, 293, 78, 168, 0, 294, 228, 229, 295, 168, 0, 0, 231]), (12, [261, 79, 220, 80, 124, 0, 0, 262, 263, 81, 124, 124, 0, 264]), (6, [0, 0, 265, 266, 130, 266, 0, 180, 181, 267, 130, 130, 130, 266]), (3, [296, 136, 137, 0, 0, 0, 138, 297, 298, 139, 233, 299, 300, 301]), (1, [291, 0, 0, 291, 200, 291, 200, 291, 291, 0, 200, 200, 200, 291]), (8, [302, 0, 0, 302, 302, 302, 83, 302, 0, 303, 302, 302, 94, 302]), (12, [304, 305, 306, 84, 124, 0, 0, 307, 308, 309, 124, 124, 0, 310]), (7, [311, 0, 85, 311, 311, 311, 88, 0, 0, 312, 311, 311, 91, 311]), (13, [0, 143, 144, 144, 313, 144, 0, 86, 314, 148, 313, 313, 87, 0]), (0, [0, 0, 315, 316, 209, 316, 209, 0, 210, 317, 209, 209, 209, 316]), (3, [145, 136, 137, 0, 0, 0, 254, 255, 256, 139, 318, 141, 142, 276]), (13, [0, 143, 144, 144, 313, 144, 0, 89, 212, 148, 313, 313, 90, 0]), (0, [0, 0, 315, 316, 213, 316, 213, 0, 214, 317, 213, 213, 213, 316]), (3, [145, 136, 137, 0, 0, 0, 254, 259, 154, 139, 318, 141, 142, 276]), (13, [0, 143, 144, 144, 313, 144, 0, 92, 212, 148, 313, 313, 93, 0]), (0, [0, 0, 315, 316, 213, 316, 213, 0, 214, 317, 213, 213, 213, 316]), (3, [145, 136, 137, 0, 0, 0, 260, 259, 154, 139, 318, 141, 142, 276]), (12, [261, 95, 306, 96, 124, 0, 0, 262, 263, 114, 124, 124, 0, 264]), (6, [0, 0, 319, 320, 130, 320, 0, 180, 181, 321, 130, 130, 130, 320])]
private def br_3 : List (Nat × List Nat) := [(7, [311, 0, 97, 311, 311, 311, 104, 0, 0, 312, 311, 311, 107, 311]), (13, [0, 143, 144, 144, 313, 144, 0, 98, 314, 148, 313, 313, 99, 0]), (0, [0, 0, 315, 316, 209, 316, 209, 0, 210, 317, 209, 209, 209, 316]), (11, [322, 323, 100, 324, 168, 0, 325, 326, 327, 328, 168, 0, 0, 103]), (3, [145, 136, 137, 0, 0, 0, 138, 255, 256, 139, 318, 299, 101, 102]), (9, [329, 329, 0, 0, 329, 329, 329, 329, 329, 0, 329, 329, 274, 329]), (5, [158, 159, 160, 160, 330, 0, 0, 162, 163, 164, 330, 330, 161, 0]), (5, [331, 332, 333, 333, 334, 0, 0, 335, 336, 337, 334, 334, 338, 0]), (13, [0, 143, 144, 144, 313, 144, 0, 105, 212, 148, 313, 313, 106, 0]), (0, [0, 0, 315, 316, 213, 316, 213, 0, 214, 317, 213, 213, 213, 316]), (3, [145, 136, 137, 0, 0, 0, 138, 259, 154, 139, 318, 285, 339, 340]), (13, [0, 143, 144, 144, 313, 144, 0, 108, 212, 148, 313, 313, 109, 0]), (0, [0, 0, 315, 316, 213, 316, 213, 0, 214, 317, 213, 213, 213, 316]), (11, [322, 323, 110, 324, 168, 0, 325, 326, 327, 328, 168, 0, 0, 113]), (3, [145, 136, 137, 0, 0, 0, 138, 259, 154, 139, 318, 299, 111, 112]), (9, [329, 329, 0, 0, 329, 329, 329, 329, 329, 0, 329, 329, 287, 329]), (5, [158, 159, 160, 160, 330, 0, 0, 162, 284, 164, 330, 330, 161, 0]), (5, [331, 332, 333, 333, 334, 0, 0, 335, 341, 337, 334, 334, 338, 0]), (1, [342, 0, 0, 342, 200, 342, 200, 342, 342, 0, 200, 200, 200, 342])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(389, 15994), (8613, 7770), (388, 15995), (260, 16123), (8581, 7802), (6, 15865), (6, 16377), (6549, 9834), (6164, 10219), (110, 7184), (6548, 9835), (6420, 9963), (14741, 1642), (6228, 10155), (6166, 9320), (8239, 7248), (6612, 9771), (6484, 9899), (6166, 9832), (6230, 9641), (6230, 10153), (14, 15857), (12, 15857), (78, 15793), (524, 15857), (118, 1032), (6156, 9713), (4108, 11761), (8238, 7633), (8236, 7633), (15, 15408), (15, 15792)]
private def lf_1 : List (Nat × Nat) := [(15, 15664), (8748, 7633), (117, 1930), (6230, 9257), (142, 15473), (142, 15729), (6230, 9769), (268, 15601), (245, 1802), (6230, 9385), (6230, 9897), (8270, 7601), (46, 7633), (44, 7633), (8207, 7216), (8207, 7600), (8207, 7472), (556, 7633), (2453, 9834), (2070, 9705), (2068, 10219), (110, 3088), (2452, 9835), (2324, 9963), (2580, 9705), (10645, 1642), (8629, 1610), (2060, 9713), (8628, 1547), (8500, 1675), (116, 1802), (8247, 1352)]
private def lf_2 : List (Nat × Nat) := [(268, 15472), (8239, 7632), (8239, 7504), (8247, 1864), (437, 9802), (436, 9803), (308, 9931), (2134, 9257), (2134, 9769), (4140, 3537), (118, 7561), (118, 7560), (118, 7432), (118, 7176), (118, 15753), (118, 5513), (118, 5512), (118, 5384), (118, 5128), (118, 13705), (6676, 9707), (8621, 7250), (70, 15801), (70, 16313), (70, 15545), (70, 16057), (70, 15416), (197, 16186), (69, 16314), (70, 15417), (8364, 7249), (8364, 7505)]
private def lf_3 : List (Nat × Nat) := [(70, 15929), (8492, 7377), (8366, 7249), (8366, 7505), (516, 15867), (6214, 9657), (6214, 10169), (6533, 9850), (6150, 9721), (6148, 10235), (6532, 9851), (6404, 9979), (6660, 9721), (14725, 1658), (2437, 9850), (2054, 9721), (2052, 10235), (2436, 9851), (2308, 9979), (2564, 9721), (10629, 1658), (10661, 1610), (2150, 1032), (10660, 1547), (10532, 1675), (2149, 1930), (6214, 9273), (6214, 9785), (2148, 1802), (10279, 1352), (10279, 1864), (2469, 9802)]
private def lf_4 : List (Nat × Nat) := [(2468, 9803), (2340, 9931), (2118, 9401), (2118, 9913), (2118, 13497), (2118, 9272), (2245, 10042), (12332, 3537), (2117, 10170), (2118, 9273), (2118, 9785), (78, 15408), (140, 15408), (268, 15408), (10276, 1032), (14348, 1521), (142, 15408), (78, 15537), (110, 7569), (110, 7568), (110, 7440), (110, 15761), (6212, 10171), (6150, 9336), (6150, 9848), (6214, 9401), (6214, 9913), (6214, 9272), (6341, 10042), (6213, 10170), (6156, 10227), (8365, 7762)]
private def lf_5 : List (Nat × Nat) := [(8365, 8018), (12300, 3569), (110, 3473), (2054, 9465), (110, 3472), (110, 3344), (2564, 9465), (110, 11665), (2060, 9457), (300, 7377), (6156, 9457), (14348, 1265), (8621, 7762), (2150, 5257), (2150, 5256), (2150, 13449), (6660, 9723), (2054, 13817), (2052, 14331), (2118, 13753), (2564, 13817), (2150, 5513), (2150, 5512), (2150, 5384), (2060, 13809), (2150, 5128), (2150, 13705), (4166, 11705), (4166, 12217), (4485, 11898), (4102, 11769), (4100, 12283)]
private def lf_6 : List (Nat × Nat) := [(4484, 11899), (4356, 12027), (4612, 11769), (12677, 3706), (4166, 11449), (4166, 11961), (4166, 11320), (4293, 12090), (4165, 12218), (4166, 11321), (4166, 11833), (12324, 1032), (4164, 12219), (4102, 11384), (4102, 11896), (12324, 3995), (12324, 3610), (12324, 3096), (12324, 4059), (12324, 3994), (12324, 3866), (12324, 3608), (4108, 12275), (12300, 3120), (4261, 11866), (46, 15825), (44, 15825), (4166, 3128), (4260, 11867), (4388, 11995), (556, 15825), (4132, 12251)]
private def lf_7 : List (Nat × Nat) := [(4108, 11505), (12300, 3313), (300, 15569), (4612, 11771)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 115 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 115
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 24 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 30 (extend g_0 2 9) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 32 (extend g_s1 8 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 50 (extend g_s2 12 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 52 (extend g_s3 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 59 (extend g_s3 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 67 (extend g_s3 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 74 (extend g_s3 7 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 52 _ sub' cert_6
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)
  · exact sound deg 4 59 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6214) (b := 9913) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)
  · exact sound deg 4 67 _ sub' cert_8
  · exact sound deg 3 74 _ sub' cert_9
  · exact good_sound (a := 6214) (b := 9401) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 76 (extend g_s2 12 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 7569) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_5
  · exact good_sound (a := 6148) (b := 10235) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 110) (b := 7568) sub' (by decide)
  · exact good_sound (a := 110) (b := 7440) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_10
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 110) (b := 15761) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 77 (extend g_s1 8 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact sound deg 6 32 _ sub' cert_4
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6214) (b := 10169) sub' (by decide)
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 4 77 _ sub' cert_11
  · exact good_sound (a := 6214) (b := 9657) sub' (by decide)

private def g_s4 : Graph := extend g_0 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 83 (extend g_s4 8 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 95 (extend g_s5 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 96 (extend g_s5 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 114 (extend g_s5 12 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 7569) sub' (by decide)
  · exact sound deg 2 95 _ sub' cert_13
  · exact good_sound (a := 4100) (b := 12283) sub' (by decide)
  · exact sound deg 6 96 _ sub' cert_14
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 110) (b := 7568) sub' (by decide)
  · exact good_sound (a := 110) (b := 7440) sub' (by decide)
  · exact sound deg 2 114 _ sub' cert_15
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 110) (b := 15761) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact sound deg 5 83 _ sub' cert_12
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4166) (b := 12217) sub' (by decide)
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4166) (b := 11705) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_1
  · exact good_sound (a := 8613) (b := 7770) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_2
  · exact good_sound (a := 388) (b := 15995) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 8581) (b := 7802) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30210

theorem PEqualNP.Outside.L_lib_30210 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 11], [6, 13], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [5, 12], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30210.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
