import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30143

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [4, 8], [3, 9], [0, 5], [2, 11], [0, 1], [1, 7], [1, 4], [4, 10], [3, 12], [2, 4], [2, 9], [3, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 9 ∧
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
  a.testBit 4 && b.testBit 9 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 104, 0, 23, 0, 104, 51, 76, 104, 104, 0, 105, 104]), (3, [0, 2, 106, 0, 106, 0, 107, 108, 5, 8, 9, 109, 11]), (7, [110, 0, 3, 4, 0, 110, 110, 0, 111, 110, 112, 113, 110]), (11, [114, 115, 0, 116, 117, 118, 119, 120, 121, 0, 122, 0, 123]), (11, [114, 124, 0, 125, 117, 126, 119, 120, 127, 0, 128, 0, 129]), (1, [130, 0, 6, 7, 0, 130, 130, 130, 0, 130, 131, 132, 130]), (11, [133, 134, 0, 135, 117, 136, 137, 120, 138, 0, 139, 0, 140]), (11, [133, 134, 0, 125, 117, 136, 137, 120, 141, 0, 142, 0, 140]), (2, [143, 144, 0, 0, 145, 146, 147, 148, 149, 0, 150, 151, 152]), (11, [153, 154, 0, 125, 117, 155, 156, 120, 157, 0, 10, 0, 158]), (8, [159, 159, 160, 161, 0, 159, 159, 159, 0, 159, 0, 162, 159]), (2, [143, 144, 0, 0, 145, 146, 147, 148, 149, 0, 150, 151, 12]), (11, [163, 164, 0, 125, 117, 165, 166, 120, 167, 0, 168, 0, 13]), (9, [169, 169, 170, 0, 14, 171, 169, 169, 169, 0, 169, 172, 0]), (4, [173, 174, 0, 175, 0, 176, 177, 178, 179, 15, 180, 0, 19]), (7, [181, 0, 123, 181, 0, 16, 181, 0, 182, 181, 183, 184, 17]), (12, [185, 186, 187, 0, 187, 0, 188, 189, 190, 191, 192, 193, 0]), (12, [194, 18, 187, 0, 187, 0, 195, 196, 197, 191, 198, 193, 0]), (5, [0, 0, 199, 199, 199, 0, 200, 201, 202, 203, 204, 205, 203]), (7, [181, 0, 123, 181, 0, 20, 181, 0, 182, 181, 183, 184, 21]), (12, [185, 186, 187, 0, 206, 0, 188, 189, 190, 191, 192, 193, 0]), (12, [194, 22, 187, 0, 206, 0, 195, 196, 197, 191, 198, 193, 0]), (5, [0, 0, 199, 199, 199, 0, 200, 201, 202, 203, 204, 205, 203]), (2, [207, 24, 0, 0, 145, 26, 208, 148, 31, 0, 35, 151, 45]), (7, [209, 0, 25, 209, 0, 209, 209, 0, 210, 209, 211, 212, 209]), (11, [114, 115, 0, 125, 117, 118, 119, 120, 121, 0, 122, 0, 123]), (7, [213, 0, 27, 213, 0, 28, 213, 0, 214, 213, 215, 216, 213]), (11, [114, 115, 0, 125, 117, 118, 119, 120, 121, 0, 122, 0, 123]), (3, [0, 110, 217, 0, 217, 0, 29, 30, 218, 146, 219, 220, 146]), (0, [0, 0, 221, 222, 221, 223, 0, 224, 225, 223, 226, 227, 223]), (6, [228, 0, 229, 230, 229, 228, 0, 0, 231, 228, 232, 233, 228]), (1, [234, 0, 32, 234, 0, 234, 234, 234, 0, 234, 235, 236, 234])]
private def br_1 : List (Nat × List Nat) := [(7, [237, 0, 33, 237, 0, 237, 237, 0, 34, 237, 238, 239, 237]), (11, [114, 240, 0, 125, 117, 241, 119, 120, 138, 0, 139, 0, 242]), (11, [114, 240, 0, 125, 117, 241, 119, 120, 138, 0, 139, 0, 242]), (8, [243, 243, 36, 243, 0, 243, 243, 243, 0, 243, 0, 244, 243]), (1, [245, 0, 37, 245, 0, 245, 245, 245, 0, 245, 41, 246, 245]), (7, [247, 0, 38, 247, 0, 247, 247, 0, 39, 247, 40, 248, 247]), (11, [114, 249, 0, 125, 117, 250, 119, 120, 251, 0, 160, 0, 252]), (11, [114, 240, 0, 125, 117, 241, 119, 120, 251, 0, 160, 0, 242]), (11, [114, 249, 0, 125, 117, 250, 119, 120, 251, 0, 160, 0, 252]), (7, [247, 0, 42, 247, 0, 247, 247, 0, 43, 247, 44, 248, 247]), (11, [114, 249, 0, 125, 117, 250, 119, 120, 251, 0, 160, 0, 252]), (11, [114, 240, 0, 125, 117, 241, 119, 120, 251, 0, 160, 0, 242]), (11, [114, 249, 0, 125, 117, 250, 119, 120, 251, 0, 160, 0, 252]), (5, [0, 0, 253, 46, 253, 0, 254, 255, 47, 203, 49, 205, 203]), (12, [256, 257, 187, 0, 187, 0, 258, 189, 259, 260, 261, 262, 0]), (1, [263, 0, 48, 263, 0, 264, 263, 263, 0, 264, 265, 266, 264]), (11, [267, 268, 0, 269, 117, 270, 271, 120, 138, 0, 139, 0, 272]), (8, [273, 274, 50, 273, 0, 274, 273, 273, 0, 274, 0, 275, 274]), (11, [276, 277, 0, 278, 117, 279, 280, 120, 281, 0, 160, 0, 282]), (0, [0, 0, 283, 283, 283, 52, 0, 284, 57, 60, 61, 285, 63]), (3, [0, 286, 106, 0, 106, 0, 223, 108, 287, 53, 288, 109, 54]), (2, [143, 289, 0, 0, 145, 290, 291, 148, 292, 0, 293, 151, 294]), (2, [143, 289, 0, 0, 145, 290, 291, 148, 292, 0, 293, 151, 55]), (11, [163, 295, 0, 125, 117, 296, 297, 120, 298, 0, 299, 0, 56]), (12, [185, 300, 187, 0, 187, 0, 300, 300, 300, 191, 300, 193, 0]), (11, [114, 301, 0, 125, 117, 302, 303, 120, 58, 0, 59, 0, 304]), (1, [141, 0, 138, 141, 0, 305, 306, 307, 0, 305, 308, 309, 305]), (1, [142, 0, 139, 142, 0, 305, 306, 307, 0, 305, 308, 310, 305]), (11, [114, 295, 0, 125, 117, 311, 297, 120, 298, 0, 299, 0, 312]), (11, [114, 313, 0, 125, 117, 314, 315, 120, 316, 0, 62, 0, 317]), (8, [161, 318, 160, 161, 0, 318, 319, 320, 0, 318, 0, 321, 318]), (11, [114, 295, 0, 125, 117, 311, 297, 120, 298, 0, 299, 0, 64])]
private def br_2 : List (Nat × List Nat) := [(3, [0, 286, 106, 0, 106, 0, 223, 108, 287, 322, 288, 109, 65]), (2, [143, 289, 0, 0, 145, 222, 291, 148, 292, 0, 293, 151, 66]), (9, [169, 323, 170, 0, 67, 171, 323, 323, 323, 0, 323, 172, 0]), (4, [173, 324, 0, 175, 0, 325, 326, 178, 327, 68, 328, 0, 72]), (7, [181, 0, 123, 181, 0, 69, 181, 0, 182, 181, 183, 184, 70]), (12, [329, 186, 187, 0, 187, 0, 330, 189, 190, 191, 192, 193, 0]), (5, [0, 0, 253, 71, 253, 0, 200, 201, 331, 203, 332, 205, 203]), (12, [199, 333, 187, 0, 187, 0, 333, 333, 333, 260, 333, 262, 0]), (7, [181, 0, 123, 181, 0, 73, 181, 0, 182, 181, 183, 184, 74]), (12, [329, 186, 187, 0, 206, 0, 330, 189, 190, 191, 192, 193, 0]), (5, [0, 0, 253, 75, 253, 0, 200, 201, 331, 203, 332, 205, 203]), (12, [199, 333, 187, 0, 206, 0, 333, 333, 333, 260, 333, 262, 0]), (6, [334, 0, 334, 334, 334, 77, 0, 0, 84, 87, 88, 335, 90]), (11, [114, 336, 0, 125, 117, 78, 119, 120, 337, 0, 338, 0, 80]), (3, [0, 339, 106, 0, 106, 0, 79, 228, 340, 165, 341, 109, 165]), (0, [0, 0, 342, 342, 342, 223, 0, 343, 302, 223, 314, 344, 223]), (12, [185, 345, 81, 0, 346, 0, 330, 345, 345, 191, 345, 193, 0]), (3, [0, 339, 106, 0, 106, 0, 82, 228, 340, 347, 341, 109, 83]), (0, [0, 0, 342, 342, 342, 223, 0, 348, 304, 223, 317, 344, 223]), (2, [143, 349, 0, 0, 145, 146, 147, 350, 351, 0, 352, 151, 187]), (11, [114, 353, 0, 125, 117, 354, 119, 120, 85, 0, 86, 0, 355]), (1, [141, 0, 138, 141, 0, 264, 141, 356, 0, 264, 357, 266, 264]), (1, [142, 0, 139, 142, 0, 264, 142, 356, 0, 264, 357, 266, 264]), (11, [114, 336, 0, 125, 117, 358, 119, 120, 337, 0, 338, 0, 359]), (11, [114, 360, 0, 125, 117, 361, 119, 120, 362, 0, 89, 0, 363]), (8, [161, 274, 160, 161, 0, 274, 161, 364, 0, 274, 0, 275, 274]), (11, [114, 336, 0, 125, 117, 358, 119, 120, 337, 0, 338, 0, 91]), (3, [0, 339, 106, 0, 106, 0, 92, 228, 340, 347, 341, 109, 93]), (0, [0, 0, 342, 342, 342, 223, 0, 348, 304, 223, 317, 344, 223]), (2, [143, 349, 0, 0, 145, 230, 147, 350, 351, 0, 352, 151, 94]), (9, [169, 365, 170, 0, 95, 171, 323, 365, 365, 0, 365, 172, 0]), (4, [173, 366, 0, 175, 0, 367, 177, 178, 368, 96, 369, 0, 100])]
private def br_3 : List (Nat × List Nat) := [(7, [181, 0, 123, 181, 0, 97, 181, 0, 182, 181, 183, 184, 98]), (12, [370, 186, 187, 0, 187, 0, 371, 372, 190, 191, 192, 193, 0]), (5, [0, 0, 253, 99, 253, 0, 200, 201, 373, 203, 374, 205, 203]), (12, [199, 375, 187, 0, 187, 0, 333, 375, 375, 260, 375, 262, 0]), (7, [181, 0, 123, 181, 0, 101, 181, 0, 182, 181, 183, 184, 102]), (12, [370, 186, 187, 0, 206, 0, 371, 372, 190, 191, 192, 193, 0]), (5, [0, 0, 253, 103, 253, 0, 200, 201, 373, 203, 374, 205, 203]), (12, [199, 375, 187, 0, 206, 0, 333, 375, 375, 260, 375, 262, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(221, 5922), (221, 7970), (28, 6115), (220, 5923), (156, 5987), (2076, 6115), (30, 4833), (30, 6113), (30, 5857), (30, 6881), (2257, 5934), (2066, 4845), (2074, 4837), (2064, 6127), (2098, 4813), (2256, 5935), (2192, 5999), (2320, 4845), (3088, 4845), (6194, 717), (2066, 4841), (2265, 5926), (2098, 4809), (2320, 4841), (3088, 4841), (6194, 713), (284, 4835), (284, 5859), (284, 6883), (2067, 5900), (2066, 5900), (2328, 4839)]
private def lf_1 : List (Nat × Nat) := [(2098, 5900), (2130, 5900), (2320, 4847), (3088, 4847), (6194, 1804), (2320, 4843), (3088, 4843), (23, 4616), (22, 4616), (20, 6123), (54, 4616), (86, 4616), (148, 5995), (276, 4616), (1044, 4616), (2068, 6123), (4150, 520), (2067, 5644), (2066, 5644), (2098, 5644), (2130, 5644), (2320, 5644), (6194, 1548), (1052, 5091), (3088, 5103), (3088, 5099), (1052, 7139), (2067, 4616), (2066, 4616), (2098, 4616), (2130, 4616), (2320, 4616)]
private def lf_2 : List (Nat × Nat) := [(3088, 4616), (4124, 1987), (6168, 516), (4124, 2019), (4124, 2560), (19, 4616), (18, 4616), (217, 5926), (50, 4616), (82, 4616), (144, 5999), (272, 4616), (1040, 4616), (4150, 713), (4150, 1993), (4150, 1737), (4150, 2761), (6353, 1838), (4118, 745), (4116, 2027), (4308, 1835), (4244, 1899), (4372, 745), (31, 4608), (5140, 745), (31, 6656), (62, 4801), (31, 4800), (31, 4736), (62, 6081), (62, 5825), (60, 6083)]
private def lf_3 : List (Nat × Nat) := [(31, 4832), (31, 4768), (6162, 1836), (31, 4640), (6162, 1580), (31, 6688), (4112, 2031), (213, 5930), (212, 5931), (22, 4841), (22, 6121), (22, 5865), (22, 6889), (54, 4809), (54, 6089), (54, 5833), (54, 6857), (28, 4833), (284, 4833), (1052, 4833), (2076, 4833), (53, 6090), (54, 4617), (94, 4641), (94, 4769), (54, 5897), (54, 5641), (94, 6689), (156, 4705), (117, 6026), (54, 4681), (54, 5961)]
private def lf_4 : List (Nat × Nat) := [(54, 5705), (156, 6753), (276, 4843), (276, 5867), (276, 6891), (276, 4841), (276, 5865), (276, 6889), (2066, 6125), (2098, 6093), (6194, 1997), (1044, 5099), (1044, 7147), (1044, 4843), (1044, 6891), (1044, 4841), (1044, 6889), (2066, 5869), (2098, 5837), (2320, 5871), (6194, 1741), (4148, 1995), (4340, 1803), (4276, 1867), (4119, 552), (4118, 552), (4182, 552), (4372, 552), (60, 4608), (5140, 552), (60, 6656), (4404, 715)]
private def lf_5 : List (Nat × Nat) := [(221, 4642), (4404, 1739), (221, 6690), (2067, 5932), (2066, 5932), (2075, 5924), (2352, 4815), (2130, 5932), (6448, 719), (5172, 971), (221, 4898), (221, 6946), (2067, 5676), (2066, 5676), (2075, 5668), (3120, 5071), (2130, 5676), (2320, 5676), (7216, 975), (29, 6114), (157, 5986), (2077, 6114), (30, 4641), (284, 4641), (1052, 4641), (22, 4649), (53, 4616), (86, 4649), (276, 4649), (1044, 4649), (4149, 520), (2066, 4649)]
private def lf_6 : List (Nat × Nat) := [(2097, 4616), (2130, 4649), (2320, 4649), (3088, 4649), (61, 6082), (2066, 5933), (2098, 5901), (2130, 5933), (6194, 1805), (285, 4642), (285, 4834), (285, 4770), (285, 5858), (285, 6690), (285, 7906), (2098, 4617), (6194, 521), (2066, 5677), (2098, 5645), (2130, 5677), (2320, 5677), (6194, 1549), (1053, 4898), (1053, 5090), (1053, 5026), (1053, 6946), (6193, 520), (4124, 1986), (18, 4649), (50, 4617), (82, 4649), (272, 4649)]
private def lf_7 : List (Nat × Nat) := [(1040, 4649), (62, 4609), (6352, 1839), (31, 6112), (31, 5856), (60, 6082), (93, 6050), (2141, 6050), (2066, 4713), (2320, 4713), (3088, 4713), (30, 4705), (284, 4705), (1052, 4705), (29, 6050), (2225, 5966), (2077, 6050), (125, 6018), (6160, 2031), (6194, 520), (6321, 1870), (22, 4713), (148, 4713), (276, 4713), (1044, 4713), (2066, 5997), (2098, 5965), (6194, 1869), (349, 4770), (349, 5794), (2098, 4681), (6194, 585)]
private def lf_8 : List (Nat × Nat) := [(2066, 5741), (2098, 5709), (2320, 5741), (6194, 1613), (1117, 5026), (4124, 1922), (18, 4713), (50, 4681), (272, 4713), (1040, 4713), (62, 4673), (31, 4672), (6288, 1903), (31, 6048), (31, 5792), (60, 6018)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 104 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 104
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_s1 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 9 (extend g_s1 3 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 3 12

private def g_s3 : Graph := extend g_s2 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 13 (extend g_s3 11 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2067) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2066) (b := 4616) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2265) (b := 5926) sub' (by decide)
  · exact good_sound (a := 2064) (b := 6127) sub' (by decide)
  · exact good_sound (a := 2098) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2130) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2192) (b := 5999) sub' (by decide)
  · exact good_sound (a := 2320) (b := 4616) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3088) (b := 4616) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 13 _ sub' cert_4

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 4616) sub' (by decide)
  · exact good_sound (a := 22) (b := 4616) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 6123) sub' (by decide)
  · exact good_sound (a := 54) (b := 4616) sub' (by decide)
  · exact good_sound (a := 86) (b := 4616) sub' (by decide)
  · exact good_sound (a := 148) (b := 5995) sub' (by decide)
  · exact good_sound (a := 276) (b := 4616) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1044) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2068) (b := 6123) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 220) (b := 5923) sub' (by decide)
  · exact good_sound (a := 156) (b := 5987) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact sound deg 2 8 _ sub' cert_2
  · exact sound deg 3 9 _ sub' cert_3
  · exact good_sound (a := 2076) (b := 6115) sub' (by decide)
  · exact node_2 deg sub'

private def g_s4 : Graph := extend g_0 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 24 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 26 (extend g_s4 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 31 (extend g_s4 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 35 (extend g_s4 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 45 (extend g_s4 2 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 213) (b := 5930) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 6123) sub' (by decide)
  · exact sound deg 4 26 _ sub' cert_6
  · exact good_sound (a := 212) (b := 5931) sub' (by decide)
  · exact good_sound (a := 148) (b := 5995) sub' (by decide)
  · exact sound deg 4 31 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact sound deg 5 35 _ sub' cert_8
  · exact good_sound (a := 2068) (b := 6123) sub' (by decide)
  · exact sound deg 4 45 _ sub' cert_9

private def g_s5 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 52 (extend g_s5 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 57 (extend g_s5 0 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 60 (extend g_s5 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 61 (extend g_s5 0 10) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 0 12

private def g_s7 : Graph := extend g_s6 11 12

private def g_s8 : Graph := extend g_s7 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 66 (extend g_s8 2 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 4616) sub' (by decide)
  · exact good_sound (a := 22) (b := 4649) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 6123) sub' (by decide)
  · exact good_sound (a := 54) (b := 4617) sub' (by decide)
  · exact good_sound (a := 86) (b := 4649) sub' (by decide)
  · exact good_sound (a := 148) (b := 5995) sub' (by decide)
  · exact good_sound (a := 276) (b := 4649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1044) (b := 4649) sub' (by decide)
  · exact good_sound (a := 2068) (b := 6123) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_14

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 30) (b := 4641) sub' (by decide)
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 94) (b := 4641) sub' (by decide)
  · exact good_sound (a := 156) (b := 5987) sub' (by decide)
  · exact good_sound (a := 284) (b := 4641) sub' (by decide)
  · exact good_sound (a := 6193) (b := 520) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4641) sub' (by decide)
  · exact good_sound (a := 2076) (b := 6115) sub' (by decide)
  · exact node_8 deg sub'

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2257) (b := 5934) sub' (by decide)
  · exact good_sound (a := 2066) (b := 4649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2265) (b := 5926) sub' (by decide)
  · exact good_sound (a := 2064) (b := 6127) sub' (by decide)
  · exact good_sound (a := 2098) (b := 4617) sub' (by decide)
  · exact good_sound (a := 2130) (b := 4649) sub' (by decide)
  · exact good_sound (a := 2192) (b := 5999) sub' (by decide)
  · exact good_sound (a := 2320) (b := 4649) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3088) (b := 4649) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 29) (b := 6114) sub' (by decide)
  · exact good_sound (a := 29) (b := 6114) sub' (by decide)
  · exact good_sound (a := 29) (b := 6114) sub' (by decide)
  · exact sound deg 5 52 _ sub' cert_10
  · exact absurd (by decide) hn
  · exact good_sound (a := 157) (b := 5986) sub' (by decide)
  · exact sound deg 3 57 _ sub' cert_11
  · exact sound deg 2 60 _ sub' cert_12
  · exact sound deg 3 61 _ sub' cert_13
  · exact good_sound (a := 2077) (b := 6114) sub' (by decide)
  · exact node_6 deg sub'

private def g_s9 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 77 (extend g_s9 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 84 (extend g_s9 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 87 (extend g_s9 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 88 (extend g_s9 6 10) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 6 12

private def g_s11 : Graph := extend g_s10 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 92 (extend g_s11 3 6) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 94 (extend g_s12 2 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 4616) sub' (by decide)
  · exact good_sound (a := 22) (b := 4713) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 20) (b := 6123) sub' (by decide)
  · exact good_sound (a := 54) (b := 4681) sub' (by decide)
  · exact good_sound (a := 86) (b := 4616) sub' (by decide)
  · exact good_sound (a := 148) (b := 4713) sub' (by decide)
  · exact good_sound (a := 276) (b := 4713) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1044) (b := 4713) sub' (by decide)
  · exact good_sound (a := 2068) (b := 6123) sub' (by decide)
  · exact sound deg 6 94 _ sub' cert_20

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 30) (b := 4705) sub' (by decide)
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 6115) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 92 _ sub' cert_19
  · exact good_sound (a := 156) (b := 4705) sub' (by decide)
  · exact good_sound (a := 284) (b := 4705) sub' (by decide)
  · exact good_sound (a := 6194) (b := 520) sub' (by decide)
  · exact good_sound (a := 1052) (b := 4705) sub' (by decide)
  · exact good_sound (a := 2076) (b := 6115) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2257) (b := 5934) sub' (by decide)
  · exact good_sound (a := 2066) (b := 4713) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2265) (b := 5926) sub' (by decide)
  · exact good_sound (a := 2064) (b := 6127) sub' (by decide)
  · exact good_sound (a := 2098) (b := 4681) sub' (by decide)
  · exact good_sound (a := 2256) (b := 5935) sub' (by decide)
  · exact good_sound (a := 2192) (b := 5999) sub' (by decide)
  · exact good_sound (a := 2320) (b := 4713) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3088) (b := 4713) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 93) (b := 6050) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 93) (b := 6050) sub' (by decide)
  · exact good_sound (a := 93) (b := 6050) sub' (by decide)
  · exact good_sound (a := 93) (b := 6050) sub' (by decide)
  · exact sound deg 5 77 _ sub' cert_15
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 84 _ sub' cert_16
  · exact sound deg 2 87 _ sub' cert_17
  · exact sound deg 3 88 _ sub' cert_18
  · exact good_sound (a := 2141) (b := 6050) sub' (by decide)
  · exact node_10 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 221) (b := 5922) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 221) (b := 5922) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 221) (b := 5922) sub' (by decide)
  · exact good_sound (a := 221) (b := 5922) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 221) (b := 7970) sub' (by decide)
  · exact good_sound (a := 221) (b := 5922) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30143

theorem PEqualNP.Outside.L_lib_30143 : let N : List (List ℕ) := [[1, 6], [4, 8], [3, 9], [0, 5], [2, 11], [0, 1], [1, 7], [1, 4], [4, 10], [3, 12], [2, 4], [2, 9], [3, 5]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30143.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
