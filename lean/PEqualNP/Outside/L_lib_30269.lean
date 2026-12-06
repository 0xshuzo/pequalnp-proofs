import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30269

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 14], [6, 15], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 9 ∧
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
  a.testBit 0 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 63, 2, 63, 0, 0, 64, 10, 33, 63, 63, 63, 0, 65, 66, 67]), (5, [0, 68, 69, 68, 69, 0, 0, 70, 71, 69, 68, 68, 68, 69, 69, 69]), (8, [72, 3, 0, 73, 74, 75, 76, 72, 0, 0, 77, 78, 79, 80, 81, 82]), (7, [83, 0, 4, 84, 85, 86, 87, 0, 0, 7, 88, 89, 90, 91, 92, 93]), (10, [94, 94, 0, 0, 95, 96, 97, 98, 99, 100, 0, 5, 6, 101, 102, 103]), (3, [104, 105, 106, 0, 0, 107, 108, 109, 110, 106, 105, 0, 111, 112, 113, 114]), (11, [115, 116, 117, 117, 0, 118, 119, 120, 121, 117, 116, 0, 0, 122, 123, 124]), (10, [94, 94, 0, 0, 95, 96, 97, 98, 99, 125, 0, 8, 9, 101, 102, 103]), (3, [126, 127, 106, 0, 0, 128, 129, 109, 110, 106, 127, 0, 111, 130, 131, 132]), (11, [133, 134, 117, 117, 0, 135, 136, 120, 121, 117, 134, 0, 0, 137, 138, 139]), (0, [0, 0, 140, 141, 142, 143, 144, 0, 145, 11, 146, 147, 148, 149, 150, 151]), (5, [0, 68, 152, 68, 152, 0, 0, 12, 153, 152, 68, 68, 68, 152, 152, 152]), (6, [0, 0, 154, 13, 154, 155, 0, 156, 157, 154, 16, 19, 25, 154, 154, 154]), (10, [158, 158, 0, 0, 159, 160, 161, 162, 14, 125, 0, 163, 164, 165, 166, 167]), (7, [168, 0, 169, 170, 171, 172, 173, 0, 0, 15, 174, 175, 176, 177, 178, 179]), (8, [180, 180, 0, 181, 182, 183, 184, 185, 0, 0, 180, 186, 187, 188, 189, 190]), (1, [191, 0, 0, 192, 193, 194, 195, 196, 17, 197, 0, 198, 199, 200, 201, 202]), (7, [168, 0, 203, 204, 205, 172, 206, 0, 0, 18, 207, 175, 176, 208, 209, 179]), (8, [210, 210, 0, 211, 212, 213, 214, 215, 0, 0, 216, 217, 218, 219, 220, 221]), (2, [222, 20, 0, 0, 0, 223, 224, 225, 226, 227, 23, 228, 229, 230, 231, 232]), (8, [72, 21, 0, 233, 234, 75, 235, 72, 0, 0, 236, 237, 238, 239, 240, 82]), (3, [241, 241, 22, 0, 0, 242, 243, 244, 245, 127, 241, 0, 246, 247, 248, 249]), (10, [158, 158, 0, 0, 159, 160, 161, 162, 250, 251, 0, 106, 164, 165, 166, 167]), (1, [191, 0, 0, 252, 253, 194, 254, 196, 24, 255, 0, 256, 199, 257, 258, 202]), (8, [259, 259, 0, 260, 261, 262, 263, 215, 0, 0, 216, 264, 218, 265, 266, 267]), (2, [222, 26, 0, 0, 0, 223, 268, 225, 226, 227, 31, 228, 229, 269, 270, 271]), (8, [72, 27, 0, 233, 234, 75, 235, 72, 0, 0, 236, 237, 238, 239, 240, 82]), (9, [28, 0, 0, 272, 273, 273, 273, 274, 275, 0, 276, 277, 273, 273, 273, 273]), (11, [278, 278, 29, 278, 0, 279, 280, 281, 282, 134, 278, 0, 0, 283, 284, 285]), (10, [158, 158, 0, 0, 159, 160, 161, 162, 250, 286, 0, 30, 117, 165, 166, 167]), (3, [287, 287, 106, 0, 0, 288, 243, 289, 290, 106, 287, 0, 291, 247, 248, 292]), (1, [191, 0, 0, 252, 253, 194, 254, 196, 32, 255, 0, 256, 293, 257, 258, 202])]
private def br_1 : List (Nat × List Nat) := [(8, [259, 259, 0, 260, 261, 262, 263, 215, 0, 0, 216, 264, 294, 265, 266, 267]), (7, [168, 0, 295, 84, 296, 172, 297, 0, 0, 34, 88, 89, 90, 298, 299, 179]), (10, [300, 300, 0, 0, 301, 302, 303, 304, 35, 125, 0, 61, 62, 305, 306, 307]), (1, [308, 0, 0, 36, 309, 310, 311, 312, 51, 197, 0, 59, 60, 313, 314, 315]), (0, [0, 0, 316, 317, 318, 319, 320, 0, 37, 44, 321, 322, 323, 324, 325, 326]), (2, [222, 38, 0, 0, 0, 327, 40, 328, 329, 330, 331, 332, 333, 41, 42, 334]), (8, [335, 39, 0, 233, 234, 75, 235, 72, 0, 0, 336, 237, 238, 239, 240, 82]), (6, [0, 0, 337, 250, 337, 338, 0, 339, 340, 337, 341, 250, 250, 337, 337, 337]), (15, [342, 343, 344, 343, 344, 0, 0, 345, 346, 344, 347, 343, 343, 344, 344, 0]), (4, [348, 349, 350, 349, 0, 0, 351, 352, 353, 350, 354, 349, 349, 0, 355, 356]), (13, [357, 358, 359, 358, 359, 0, 360, 361, 362, 359, 363, 358, 358, 0, 0, 43]), (15, [364, 365, 366, 365, 344, 0, 0, 367, 368, 366, 369, 370, 371, 372, 366, 0]), (2, [222, 45, 0, 0, 0, 327, 47, 328, 329, 330, 331, 332, 333, 48, 49, 334]), (8, [72, 46, 0, 233, 234, 75, 235, 72, 0, 0, 336, 237, 238, 239, 240, 82]), (6, [0, 0, 337, 250, 337, 338, 0, 339, 340, 337, 341, 250, 250, 337, 337, 337]), (15, [342, 343, 344, 343, 344, 0, 0, 345, 346, 344, 347, 343, 343, 344, 344, 0]), (4, [348, 349, 350, 349, 0, 0, 351, 352, 353, 350, 354, 349, 349, 0, 355, 356]), (13, [357, 358, 359, 358, 359, 0, 360, 361, 362, 359, 363, 358, 358, 0, 0, 50]), (15, [364, 365, 366, 365, 344, 0, 0, 367, 368, 366, 369, 370, 371, 372, 366, 0]), (2, [222, 52, 0, 0, 0, 327, 54, 225, 226, 227, 55, 373, 374, 56, 57, 334]), (8, [72, 53, 0, 233, 234, 75, 235, 72, 0, 0, 336, 237, 238, 239, 240, 82]), (6, [0, 0, 375, 375, 375, 375, 0, 376, 157, 375, 259, 375, 375, 375, 375, 375]), (15, [342, 343, 377, 343, 377, 0, 0, 378, 379, 377, 343, 343, 343, 377, 377, 0]), (8, [380, 380, 0, 260, 261, 381, 263, 382, 0, 0, 336, 383, 384, 265, 266, 385]), (4, [348, 349, 386, 349, 0, 0, 351, 387, 388, 386, 349, 349, 349, 0, 355, 356]), (13, [357, 358, 389, 358, 389, 0, 360, 390, 391, 389, 358, 358, 358, 0, 0, 58]), (15, [364, 365, 392, 365, 377, 0, 0, 393, 394, 392, 365, 395, 396, 397, 392, 0]), (3, [398, 127, 399, 0, 0, 400, 129, 401, 402, 399, 403, 0, 404, 130, 131, 405]), (11, [406, 134, 407, 407, 0, 408, 136, 409, 410, 407, 411, 0, 0, 137, 138, 412]), (3, [126, 127, 106, 0, 0, 128, 129, 109, 110, 106, 127, 0, 413, 130, 131, 132]), (11, [133, 134, 117, 117, 0, 135, 136, 120, 121, 117, 134, 0, 0, 137, 138, 139])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(437, 7690), (437, 7754), (437, 65098), (437, 56906), (437, 40522), (25045, 7722), (7179, 57908), (7179, 58292), (7179, 58164), (385, 65150), (6569, 58966), (433, 7694), (417, 65118), (449, 7694), (7593, 57942), (6561, 58974), (4513, 61022), (8609, 7694), (16833, 7694), (33185, 32350), (129, 65150), (6313, 58966), (177, 7694), (161, 65118), (193, 7694), (7337, 57942), (6305, 58974), (4257, 61022), (8353, 7694), (16577, 7694), (32929, 32350), (1027, 6668)]
private def lf_1 : List (Nat × Nat) := [(1075, 6668), (1059, 6668), (1091, 6668), (1155, 6668), (1283, 6668), (189, 1538), (9251, 6668), (17475, 6668), (33827, 6668), (141, 65138), (181, 1546), (3123, 524), (173, 65106), (181, 1610), (3123, 908), (3123, 780), (3123, 4620), (181, 58954), (181, 50762), (32941, 32338), (2189, 63090), (181, 3594), (5155, 2572), (2221, 63058), (181, 3658), (5155, 2956), (5155, 2828), (181, 61002), (181, 52810), (34989, 30290), (445, 1538), (397, 65138)]
private def lf_2 : List (Nat × Nat) := [(437, 1546), (429, 65106), (437, 1610), (437, 58954), (437, 50762), (33197, 32338), (2445, 63090), (437, 3594), (2477, 63058), (437, 3658), (437, 61002), (437, 52810), (35245, 30290), (53, 8074), (6185, 58966), (49, 8078), (33, 65502), (65, 8078), (309, 7818), (7209, 57942), (6177, 58974), (4129, 61022), (8225, 8078), (16449, 8078), (32801, 32734), (7307, 57908), (7307, 58164), (7211, 57940), (7307, 57972), (7211, 58324), (7211, 58196), (1027, 64508)]
private def lf_3 : List (Nat × Nat) := [(1075, 7052), (1059, 64476), (1091, 64444), (1155, 64124), (7203, 57948), (5155, 59996), (9251, 7052), (17475, 15292), (33827, 31708), (129, 65406), (189, 1794), (185, 1794), (177, 1794), (161, 65374), (193, 1794), (7305, 57974), (6273, 59262), (4225, 61310), (8353, 1794), (16577, 1794), (32929, 32606), (1283, 64252), (6537, 58998), (1331, 6796), (1315, 64220), (1347, 64188), (1411, 64124), (7459, 57948), (5411, 59996), (9507, 6796), (17731, 15036), (34083, 31452)]
private def lf_4 : List (Nat × Nat) := [(3, 65532), (6187, 58964), (51, 7052), (35, 65500), (67, 64444), (131, 65148), (445, 514), (6179, 58972), (4131, 61020), (8227, 7052), (16451, 15292), (32803, 32732), (189, 770), (185, 770), (177, 770), (193, 770), (1213, 770), (8353, 770), (16577, 770), (259, 65276), (6443, 58964), (307, 6796), (291, 65244), (323, 64188), (387, 65148), (7561, 57974), (6435, 58972), (4387, 61020), (8483, 6796), (16707, 15036), (33059, 32476), (389, 65146)]
private def lf_5 : List (Nat × Nat) := [(25691, 932), (1083, 7108), (1083, 900), (1083, 772), (1083, 516), (1083, 7044), (1083, 4996), (1083, 64452), (1083, 56260), (1083, 39876), (441, 1542), (433, 1542), (449, 1542), (1465, 518), (6529, 59006), (4481, 61054), (8609, 1542), (16833, 1542), (1035, 64500), (1067, 64468), (1099, 58292), (1163, 64116), (1291, 64116), (5163, 59988), (25675, 948), (17483, 9140), (33835, 31700), (1283, 64124), (397, 1538), (59, 1540), (51, 8076), (67, 65468)]
private def lf_6 : List (Nat × Nat) := [(1413, 514), (2099, 1540), (8227, 8076), (16451, 16316), (259, 65148), (315, 1540), (307, 1540), (291, 65116), (323, 1540), (2355, 1540), (8483, 1540), (16707, 1540), (33059, 32348), (1083, 5060), (1083, 62404), (1083, 54212), (1083, 37828), (7, 64504), (7, 62448), (7, 896), (7, 768), (7, 65528), (7, 64496), (3083, 62452), (3115, 62420), (3147, 58292), (3211, 62068), (3339, 62068), (27723, 948), (19531, 9140), (35883, 29652), (2445, 1538)]
private def lf_7 : List (Nat × Nat) := [(1035, 62452), (1067, 62420), (1163, 62068), (1291, 62068), (3123, 5004), (33835, 29652), (4131, 1540), (4387, 1540), (181, 7946), (177, 7950), (193, 7950), (8353, 7950), (16577, 7950), (1027, 6924), (1075, 6924), (1059, 6924), (1091, 6924), (1155, 6924), (9251, 6924), (17475, 6924), (33827, 6924), (3, 6924), (51, 6924), (35, 6924), (67, 6924), (131, 6924), (8227, 6924), (16451, 6924), (32803, 6924), (61, 1794), (57, 1794), (49, 7950)]
private def lf_8 : List (Nat × Nat) := [(33, 65374), (65, 7950), (1077, 6922), (2097, 1794), (4129, 61278), (8225, 7950), (16449, 7950), (32801, 32606), (421, 65114), (59, 900), (59, 772), (59, 516), (59, 1796), (59, 6916), (59, 4868), (33189, 32346), (257, 65150), (1409, 64126), (6187, 57940), (6411, 57972), (6187, 58324), (6187, 58196), (6187, 59220), (57749, 7786), (453, 65050), (6187, 57876), (6187, 58260), (6187, 58132), (6187, 59156), (405, 7786), (8613, 7706), (6187, 532)]
private def lf_9 : List (Nat × Nat) := [(8613, 7770), (6187, 916), (6187, 788), (6187, 1812), (8613, 56922), (8613, 40538), (8597, 7786), (16837, 15898), (6187, 8724), (49573, 15962), (6187, 9108), (6187, 8980), (6187, 10004), (41365, 7786), (16837, 48666), (59, 49668), (59, 50052), (59, 49924), (59, 50948), (59, 56068), (59, 54020), (59, 57860), (1083, 6916), (1083, 4868), (259, 64124), (259, 64252), (7211, 57876), (7211, 58260), (7211, 58132), (259, 1540), (291, 1540), (387, 1540)]
private def lf_10 : List (Nat × Nat) := [(6403, 1540), (4355, 1540), (33059, 1540), (7211, 532), (7211, 916), (7211, 788), (7211, 8724), (7211, 9108), (7211, 8980), (1083, 49668), (1083, 50052), (1083, 49924), (1083, 56068), (1083, 54020), (1083, 57860), (397, 64114), (2099, 524), (429, 64082), (2099, 908), (2099, 780), (2099, 1804), (2099, 4876), (33197, 31314), (2445, 62066), (4131, 2572), (2477, 62034), (4131, 2956), (4131, 2828), (4131, 3852), (35245, 29266), (3123, 4876)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 63 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 63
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
private theorem cert_0 : check 2 1 (extend g_0 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 2 (extend g_0 12 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 7

private def g_s2 : Graph := extend g_s1 0 9

private def g_s3 : Graph := extend g_s2 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 13 (extend g_s3 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 16 (extend g_s3 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 19 (extend g_s3 6 11) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 6 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 26 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 31 (extend g_s4 2 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 65146) sub' (by decide)
  · exact sound deg 6 26 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25691) (b := 932) sub' (by decide)
  · exact good_sound (a := 1083) (b := 5060) sub' (by decide)
  · exact good_sound (a := 1083) (b := 900) sub' (by decide)
  · exact good_sound (a := 1083) (b := 772) sub' (by decide)
  · exact good_sound (a := 1083) (b := 516) sub' (by decide)
  · exact sound deg 3 31 _ sub' cert_6
  · exact good_sound (a := 1083) (b := 7044) sub' (by decide)
  · exact good_sound (a := 1083) (b := 4996) sub' (by decide)
  · exact good_sound (a := 1083) (b := 62404) sub' (by decide)
  · exact good_sound (a := 1083) (b := 54212) sub' (by decide)
  · exact good_sound (a := 1083) (b := 37828) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)
  · exact sound deg 4 13 _ sub' cert_2
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57972) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7211) (b := 58324) sub' (by decide)
  · exact good_sound (a := 7211) (b := 58196) sub' (by decide)
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)
  · exact sound deg 4 16 _ sub' cert_3
  · exact sound deg 5 19 _ sub' cert_4
  · exact node_4 deg sub'
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)
  · exact good_sound (a := 7211) (b := 57940) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 25045) (b := 7722) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)
  · exact good_sound (a := 25045) (b := 7722) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 7307) (b := 58164) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)
  · exact good_sound (a := 25045) (b := 7722) sub' (by decide)
  · exact good_sound (a := 25045) (b := 7722) sub' (by decide)
  · exact good_sound (a := 25045) (b := 7722) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)
  · exact good_sound (a := 7307) (b := 57908) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 8074) sub' (by decide)
  · exact good_sound (a := 6185) (b := 58966) sub' (by decide)
  · exact good_sound (a := 49) (b := 8078) sub' (by decide)
  · exact good_sound (a := 33) (b := 65502) sub' (by decide)
  · exact good_sound (a := 65) (b := 8078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 309) (b := 7818) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 7209) (b := 57942) sub' (by decide)
  · exact good_sound (a := 6177) (b := 58974) sub' (by decide)
  · exact good_sound (a := 4129) (b := 61022) sub' (by decide)
  · exact good_sound (a := 8225) (b := 8078) sub' (by decide)
  · exact good_sound (a := 16449) (b := 8078) sub' (by decide)
  · exact good_sound (a := 32801) (b := 32734) sub' (by decide)

private def g_s5 : Graph := extend g_0 12 8

private def g_s6 : Graph := extend g_s5 7 9

private def g_s7 : Graph := extend g_s6 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 36 (extend g_s7 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 51 (extend g_s7 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 59 (extend g_s7 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 60 (extend g_s7 1 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 6924) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 36 _ sub' cert_7
  · exact good_sound (a := 51) (b := 6924) sub' (by decide)
  · exact good_sound (a := 35) (b := 6924) sub' (by decide)
  · exact good_sound (a := 67) (b := 6924) sub' (by decide)
  · exact good_sound (a := 131) (b := 6924) sub' (by decide)
  · exact sound deg 4 51 _ sub' cert_8
  · exact good_sound (a := 445) (b := 514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 59 _ sub' cert_9
  · exact sound deg 2 60 _ sub' cert_10
  · exact good_sound (a := 8227) (b := 6924) sub' (by decide)
  · exact good_sound (a := 16451) (b := 6924) sub' (by decide)
  · exact good_sound (a := 32803) (b := 6924) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 61 (extend g_s6 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 62 (extend g_s6 10 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1027) (b := 6924) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1075) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1059) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1091) (b := 6924) sub' (by decide)
  · exact good_sound (a := 1155) (b := 6924) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 445) (b := 1538) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 61 _ sub' cert_11
  · exact sound deg 2 62 _ sub' cert_12
  · exact good_sound (a := 9251) (b := 6924) sub' (by decide)
  · exact good_sound (a := 17475) (b := 6924) sub' (by decide)
  · exact good_sound (a := 33827) (b := 6924) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 181) (b := 7946) sub' (by decide)
  · exact good_sound (a := 6313) (b := 58966) sub' (by decide)
  · exact good_sound (a := 177) (b := 7950) sub' (by decide)
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact good_sound (a := 193) (b := 7950) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 7337) (b := 57942) sub' (by decide)
  · exact good_sound (a := 6305) (b := 58974) sub' (by decide)
  · exact good_sound (a := 4257) (b := 61022) sub' (by decide)
  · exact good_sound (a := 8353) (b := 7950) sub' (by decide)
  · exact good_sound (a := 16577) (b := 7950) sub' (by decide)
  · exact good_sound (a := 32929) (b := 32606) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_1
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 437) (b := 7754) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 437) (b := 65098) sub' (by decide)
  · exact good_sound (a := 437) (b := 56906) sub' (by decide)
  · exact good_sound (a := 437) (b := 40522) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30269

theorem PEqualNP.Outside.L_lib_30269 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 14], [6, 15], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30269.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
