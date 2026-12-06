import Mathlib

namespace PEqualNP.Outside.L_lib_30158

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [10, 12], [3, 11], [5, 13], [0, 6], [4, 15], [0, 7], [0, 1], [1, 9], [1, 12], [2, 12], [3, 5], [2, 3], [5, 14], [4, 5], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 4 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(13, [448, 449, 449, 450, 449, 0, 449, 449, 451, 452, 449, 453, 450, 0, 0, 454]), (3, [440, 441, 441, 0, 441, 0, 441, 441, 442, 443, 441, 444, 445, 0, 446, 447]), (1, [428, 0, 429, 430, 428, 431, 432, 433, 434, 435, 0, 436, 0, 437, 438, 439]), (15, [0, 204, 205, 230, 0, 422, 308, 411, 423, 424, 207, 425, 411, 426, 427, 0]), (1, [417, 0, 399, 400, 417, 221, 418, 175, 419, 420, 0, 421, 0, 404, 405, 406]), (10, [416, 416, 0, 319, 416, 320, 321, 321, 215, 216, 0, 217, 0, 322, 323, 218]), (7, [0, 0, 312, 313, 314, 166, 293, 0, 396, 397, 315, 415, 408, 409, 410, 317]), (0, [0, 0, 371, 372, 412, 374, 375, 85, 0, 413, 378, 379, 89, 380, 381, 414]), (7, [0, 0, 10, 291, 292, 161, 293, 0, 396, 397, 9, 407, 408, 409, 410, 411]), (1, [398, 0, 399, 400, 398, 221, 370, 175, 401, 402, 0, 403, 0, 404, 405, 406]), (10, [394, 394, 0, 284, 394, 285, 286, 286, 215, 216, 0, 395, 0, 288, 289, 290]), (8, [383, 0, 384, 385, 386, 387, 388, 383, 0, 0, 389, 390, 383, 391, 392, 393]), (0, [0, 0, 371, 372, 373, 374, 375, 376, 0, 377, 378, 379, 376, 380, 381, 382]), (7, [0, 0, 15, 367, 368, 170, 293, 0, 294, 295, 14, 331, 293, 306, 307, 308]), (1, [324, 0, 297, 369, 324, 174, 370, 175, 325, 326, 0, 327, 0, 302, 303, 304]), (10, [318, 318, 0, 360, 318, 361, 362, 321, 363, 364, 0, 159, 0, 365, 366, 160]), (2, [353, 184, 0, 0, 184, 354, 184, 355, 356, 357, 184, 0, 358, 188, 189, 359]), (11, [345, 346, 347, 0, 164, 0, 164, 348, 349, 350, 351, 0, 347, 168, 169, 352]), (14, [334, 335, 336, 337, 0, 0, 338, 339, 340, 341, 342, 343, 337, 337, 0, 344]), (15, [0, 196, 197, 198, 0, 328, 308, 308, 329, 330, 203, 331, 308, 332, 333, 0]), (1, [324, 0, 297, 298, 324, 174, 175, 175, 325, 326, 0, 327, 0, 302, 303, 304]), (10, [318, 318, 0, 319, 318, 320, 321, 321, 157, 158, 0, 159, 0, 322, 323, 160]), (7, [0, 0, 312, 313, 314, 166, 293, 0, 294, 295, 315, 316, 293, 306, 307, 317]), (0, [0, 0, 260, 261, 309, 263, 84, 85, 0, 310, 267, 268, 89, 269, 270, 311]), (7, [0, 0, 26, 291, 292, 161, 293, 0, 294, 295, 25, 305, 293, 306, 307, 308]), (1, [296, 0, 297, 298, 296, 174, 175, 175, 299, 300, 0, 301, 0, 302, 303, 304]), (10, [283, 283, 0, 284, 283, 285, 286, 286, 157, 158, 0, 287, 0, 288, 289, 290]), (8, [272, 0, 273, 274, 275, 276, 272, 277, 0, 0, 278, 279, 272, 280, 281, 282]), (0, [0, 0, 260, 261, 262, 263, 264, 265, 0, 266, 267, 268, 264, 269, 270, 271]), (2, [242, 242, 0, 0, 242, 243, 244, 245, 246, 247, 242, 0, 30, 188, 189, 259]), (10, [248, 248, 0, 249, 248, 250, 251, 252, 253, 254, 0, 255, 0, 256, 257, 258]), (1, [233, 0, 234, 173, 233, 235, 236, 237, 238, 239, 0, 240, 0, 179, 180, 241])],
    [(15, [0, 204, 205, 230, 0, 206, 198, 230, 231, 232, 207, 205, 205, 230, 230, 0]), (2, [227, 227, 0, 0, 227, 228, 229, 184, 185, 186, 227, 0, 187, 188, 189, 190]), (1, [219, 0, 220, 173, 219, 221, 222, 175, 223, 224, 0, 225, 0, 179, 180, 226]), (10, [212, 212, 0, 144, 212, 213, 214, 156, 215, 216, 0, 217, 0, 151, 152, 218]), (5, [191, 138, 139, 108, 0, 0, 210, 211, 194, 195, 142, 139, 139, 114, 115, 0]), (5, [191, 124, 125, 108, 0, 0, 208, 209, 194, 195, 128, 125, 125, 114, 115, 0]), (15, [0, 204, 205, 198, 0, 206, 198, 198, 201, 202, 207, 205, 205, 198, 198, 0]), (15, [0, 196, 197, 198, 0, 199, 198, 200, 201, 202, 203, 197, 197, 198, 198, 0]), (5, [191, 106, 107, 108, 0, 0, 192, 193, 194, 195, 113, 107, 107, 114, 115, 0]), (2, [182, 182, 0, 0, 182, 183, 184, 184, 185, 186, 182, 0, 187, 188, 189, 190]), (1, [171, 0, 172, 173, 171, 174, 175, 175, 176, 177, 0, 178, 0, 179, 180, 181]), (11, [161, 162, 163, 0, 164, 0, 164, 164, 165, 166, 167, 0, 163, 168, 169, 170]), (10, [154, 154, 0, 144, 154, 155, 156, 156, 157, 158, 0, 159, 0, 151, 152, 160]), (10, [143, 143, 0, 144, 143, 145, 146, 147, 148, 149, 0, 150, 0, 151, 152, 153]), (5, [105, 138, 139, 108, 0, 0, 140, 141, 111, 112, 142, 139, 139, 114, 115, 0]), (8, [93, 0, 94, 95, 93, 96, 97, 98, 0, 0, 99, 100, 101, 137, 103, 104]), (0, [0, 0, 80, 81, 82, 83, 84, 85, 0, 135, 87, 88, 89, 136, 91, 92]), (15, [0, 129, 130, 72, 0, 130, 131, 132, 75, 76, 133, 130, 130, 134, 79, 0]), (5, [105, 124, 125, 108, 0, 0, 126, 127, 111, 112, 128, 125, 125, 114, 115, 0]), (8, [93, 0, 94, 123, 93, 96, 97, 98, 0, 0, 99, 100, 101, 102, 103, 104]), (0, [0, 0, 80, 121, 82, 83, 84, 85, 0, 122, 87, 88, 89, 90, 91, 92]), (15, [0, 116, 117, 72, 0, 117, 118, 119, 75, 76, 120, 117, 117, 78, 79, 0]), (5, [105, 106, 107, 108, 0, 0, 109, 110, 111, 112, 113, 107, 107, 114, 115, 0]), (8, [93, 0, 94, 95, 93, 96, 97, 98, 0, 0, 99, 100, 101, 102, 103, 104]), (0, [0, 0, 80, 81, 82, 83, 84, 85, 0, 86, 87, 88, 89, 90, 91, 92]), (15, [0, 70, 71, 72, 0, 71, 73, 74, 75, 76, 77, 71, 71, 78, 79, 0]), (9, [59, 0, 60, 61, 59, 62, 63, 64, 59, 0, 65, 66, 0, 67, 68, 69])]]

def leaves : List (List (Nat × Nat)) := [
  [(785, 4098), (829, 4098), (825, 4098), (817, 4098), (849, 4098), (913, 4098), (1853, 4098), (2873, 4098), (9009, 4098), (17169, 4098), (33553, 4098), (25369, 38950), (25369, 38948), (3095, 36904), (25369, 39140), (25369, 39076), (3095, 37672), (3095, 37416), (25369, 39972), (3095, 45096), (3095, 53288), (2101, 28682), (57, 6406), (17, 28686), (49, 6406), (81, 6406), (145, 6406), (569, 6406), (3125, 28682), (2097, 28682), (3542, 36905), (8241, 6406)],
  [(16401, 6406), (32785, 6406), (273, 6660), (2357, 28682), (313, 6660), (305, 6660), (337, 6660), (401, 6660), (3381, 28682), (2353, 28682), (3798, 37161), (8497, 6660), (16657, 6660), (33041, 6660), (36054, 4905), (25369, 6182), (25369, 6180), (35863, 4136), (25369, 6372), (25369, 6308), (35863, 4904), (35863, 4648), (25369, 7204), (35863, 12328), (35863, 20520), (25361, 38950), (25361, 38948), (25361, 39140), (25361, 39076), (25361, 39972), (25, 6406), (8753, 6406)],
  [(281, 6660), (25361, 6182), (25361, 6180), (25361, 6372), (25361, 6308), (25361, 7204), (17169, 38950), (17169, 38948), (17169, 39140), (17169, 39076), (17169, 39972), (17169, 47140), (16913, 6406), (8209, 6406), (8465, 6660), (17169, 6182), (17169, 6180), (17169, 6372), (17169, 6308), (17169, 7204), (1043, 28684), (25818, 39717), (1075, 28684), (1107, 28684), (1171, 28684), (1299, 28684), (1555, 28684), (3123, 28684), (25810, 39717), (17618, 39717), (33811, 28684), (1043, 28876)],
  [(1075, 28876), (1234, 39717), (1299, 28876), (1555, 28876), (3123, 28876), (33811, 28876), (240, 6151), (240, 6150), (240, 6148), (3286, 37673), (240, 6406), (240, 6660), (240, 7172), (27862, 37673), (19670, 37673), (240, 38919), (19, 29900), (2103, 29896), (24794, 39717), (51, 29900), (210, 37677), (275, 29900), (531, 29900), (2099, 29896), (24786, 39717), (16594, 39717), (32787, 29896), (1047, 30920), (1079, 30920), (1238, 37673), (2296, 4358), (2296, 4612)],
  [(2296, 4100), (25814, 37673), (17622, 37673), (2296, 36871), (32976, 6183), (25369, 6374), (25369, 6310), (32976, 6438), (32976, 6692), (849, 38918), (849, 38916), (3127, 61640), (849, 38948), (849, 39044), (3127, 62408), (3127, 62152), (849, 39940), (913, 38918), (913, 38916), (913, 38948), (913, 39940), (25361, 6374), (25361, 6310), (17169, 6374), (17169, 6310), (1043, 28812), (1075, 28812), (1107, 28812), (1299, 28812), (1555, 28812), (3123, 28812), (33811, 28812)],
  [(19, 29836), (2103, 29832), (51, 29836), (83, 29836), (275, 29836), (531, 29836), (2099, 29832), (32787, 29832), (1047, 30856), (1079, 30856), (1111, 30856), (3127, 61576), (3127, 62344), (3127, 62088), (19, 29708), (2103, 29704), (51, 29708), (83, 29708), (147, 29708), (275, 29708), (531, 29708), (2099, 29704), (32787, 29704), (1047, 30728), (1079, 30728), (1111, 30728), (1175, 30728), (1303, 30728), (1559, 30728), (1043, 4100), (1083, 4100), (1075, 30728)],
  [(1107, 30728), (1171, 30728), (1299, 30728), (1555, 30728), (3131, 4100), (25810, 37673), (17618, 37673), (33811, 30728), (33815, 30728), (61, 4290), (57, 4290), (17, 4290), (49, 4290), (1342, 4161), (1342, 4289), (1342, 4673), (1085, 4290), (2105, 4290), (8241, 4290), (16401, 4290), (1342, 36929), (1598, 4417), (317, 4290), (313, 4290), (273, 4290), (305, 4290), (1598, 4545), (1341, 4290), (2361, 4290), (8497, 4290), (16657, 4290), (1598, 37185)],
  [(1043, 37100), (1274, 6917), (1266, 6917), (1234, 6917), (3091, 28876), (9458, 6917), (17618, 6917), (34002, 6917), (248, 6151), (208, 6151), (1087, 4288), (1087, 5056), (1087, 4800), (19, 38124), (63, 5312), (59, 5312), (275, 38124), (531, 38124), (2067, 5312), (8243, 5312), (16403, 5312), (32787, 5312), (25631, 39136), (1087, 28864), (1087, 20672), (1087, 37056), (17, 28878), (593, 6406), (32785, 4290), (2772, 36907), (248, 6660), (208, 6660)],
  [(3796, 36907), (1087, 6848), (32976, 6660), (1043, 4332), (1274, 39685), (1266, 39685), (1234, 39685), (9458, 39685), (17618, 39685), (19, 5356), (275, 5356), (531, 5356), (2107, 5312), (25631, 37088), (1087, 37824), (1087, 37568), (1087, 39104), (1087, 61632), (1087, 53440), (2164, 29449), (913, 28682), (913, 28684), (3127, 28680), (913, 28748), (2164, 29577), (3127, 29448), (3127, 29192), (913, 29704), (913, 30732), (2164, 62217), (112, 6151), (913, 6150)],
  [(913, 6148), (112, 6279), (112, 6406), (112, 6660), (913, 7172), (112, 38919), (2168, 4103), (26712, 36903), (2168, 4231), (2168, 4358), (2168, 4612), (913, 4100), (2168, 36871), (1083, 39044), (1075, 39044), (1107, 39044), (1299, 39044), (1555, 39044), (9267, 39044), (17427, 39044), (248, 38919), (208, 38919), (59, 40068), (83, 38060), (61, 4226), (57, 4226), (17, 4226), (49, 4226), (81, 4226), (1406, 4225), (1406, 4737), (1085, 4226)],
  [(2105, 4226), (8241, 4226), (16401, 4226), (1406, 36993), (1662, 4481), (317, 4226), (313, 4226), (273, 4226), (305, 4226), (337, 4226), (1341, 4226), (2361, 4226), (8497, 4226), (16657, 4226), (1662, 37249), (1043, 37036), (3091, 28812), (1087, 4992), (1087, 4736), (19, 38060), (63, 5248), (59, 5248), (275, 38060), (531, 38060), (2067, 5248), (8243, 5248), (16403, 5248), (32787, 5248), (25631, 39072), (1087, 4224), (1087, 28800), (1087, 20608)],
  [(1087, 36992), (17, 28814), (657, 6406), (32785, 4226), (1087, 6784), (1043, 4268), (19, 5292), (83, 5292), (275, 5292), (531, 5292), (2107, 5248), (25631, 37024), (1087, 37760), (1087, 37504), (1087, 39040), (1087, 61568), (1087, 53376), (19, 5120), (63, 5120), (59, 5120), (51, 5120), (83, 5120), (147, 5120), (275, 5120), (531, 5120), (2107, 5120), (8243, 5120), (16403, 5120), (32787, 5120), (3318, 4873), (1246, 45857), (3127, 4872)],
  [(3127, 4616), (3294, 45857), (3127, 4104), (17630, 45857), (3318, 37641), (3318, 13065), (9438, 54049), (3127, 12296), (3127, 13064), (3127, 12808), (11486, 54049), (3318, 45833)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 59 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 59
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
private theorem cert_0 : check 2 58 (extend g_0 12 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 4

private def g_s2 : Graph := extend g_s1 14 1

private def g_s3 : Graph := extend g_s2 9 3

private def g_s4 : Graph := extend g_s3 7 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 57 (extend g_s4 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 56 (extend g_s4 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 55 (extend g_s4 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 54 (extend g_s4 11 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 57 _ sub' cert_1
  · exact good_sound (a := 825) (b := 6150) sub' (by decide)
  · exact good_sound (a := 825) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 825) (b := 6340) sub' (by decide)
  · exact good_sound (a := 825) (b := 6276) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_2
  · exact sound deg 2 55 _ sub' cert_3
  · exact good_sound (a := 825) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 825) (b := 6148) sub' (by decide)
  · exact good_sound (a := 825) (b := 30726) sub' (by decide)
  · exact good_sound (a := 825) (b := 22534) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_4

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2292) (b := 28682) sub' (by decide)
  · exact good_sound (a := 24792) (b := 38951) sub' (by decide)
  · exact good_sound (a := 208) (b := 28682) sub' (by decide)
  · exact good_sound (a := 240) (b := 28682) sub' (by decide)
  · exact good_sound (a := 208) (b := 28682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25560) (b := 38951) sub' (by decide)
  · exact good_sound (a := 25304) (b := 38951) sub' (by decide)
  · exact good_sound (a := 3316) (b := 28682) sub' (by decide)
  · exact good_sound (a := 2288) (b := 28682) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 24784) (b := 38951) sub' (by decide)
  · exact good_sound (a := 16592) (b := 38951) sub' (by decide)
  · exact good_sound (a := 32976) (b := 28682) sub' (by decide)

private def g_s5 : Graph := extend g_s2 9 13

private def g_s6 : Graph := extend g_s5 3 4

private def g_s7 : Graph := extend g_s6 7 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 53 (extend g_s7 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 52 (extend g_s7 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 51 (extend g_s7 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 50 (extend g_s7 11 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 53 _ sub' cert_5
  · exact good_sound (a := 9009) (b := 6150) sub' (by decide)
  · exact good_sound (a := 9009) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9009) (b := 6340) sub' (by decide)
  · exact good_sound (a := 9009) (b := 6276) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_6
  · exact sound deg 2 51 _ sub' cert_7
  · exact good_sound (a := 9009) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9009) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 9009) (b := 22534) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_8

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2292) (b := 28682) sub' (by decide)
  · exact good_sound (a := 216) (b := 38951) sub' (by decide)
  · exact good_sound (a := 208) (b := 38951) sub' (by decide)
  · exact good_sound (a := 240) (b := 28682) sub' (by decide)
  · exact good_sound (a := 208) (b := 38951) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25552) (b := 38951) sub' (by decide)
  · exact good_sound (a := 25296) (b := 38951) sub' (by decide)
  · exact good_sound (a := 3316) (b := 28682) sub' (by decide)
  · exact good_sound (a := 2288) (b := 28682) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 24784) (b := 38951) sub' (by decide)
  · exact good_sound (a := 16592) (b := 38951) sub' (by decide)
  · exact good_sound (a := 32976) (b := 28682) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 4873) sub' (by decide)
  · exact good_sound (a := 9009) (b := 4106) sub' (by decide)
  · exact good_sound (a := 9009) (b := 4108) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 9009) (b := 4298) sub' (by decide)
  · exact good_sound (a := 9009) (b := 4234) sub' (by decide)
  · exact good_sound (a := 3127) (b := 4872) sub' (by decide)
  · exact good_sound (a := 3127) (b := 4616) sub' (by decide)
  · exact good_sound (a := 9009) (b := 5128) sub' (by decide)
  · exact good_sound (a := 9009) (b := 6156) sub' (by decide)
  · exact good_sound (a := 3127) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9009) (b := 20490) sub' (by decide)
  · exact good_sound (a := 3318) (b := 37641) sub' (by decide)

private def g_s8 : Graph := extend g_s2 9 14

private def g_s9 : Graph := extend g_s8 7 12

private def g_s10 : Graph := extend g_s9 13 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 49 (extend g_s10 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 48 (extend g_s10 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 47 (extend g_s10 11 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 46 (extend g_s10 11 15) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 49 _ sub' cert_9
  · exact good_sound (a := 17169) (b := 6150) sub' (by decide)
  · exact good_sound (a := 17169) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17169) (b := 6340) sub' (by decide)
  · exact good_sound (a := 17169) (b := 6276) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_10
  · exact sound deg 2 47 _ sub' cert_11
  · exact good_sound (a := 17169) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17169) (b := 6148) sub' (by decide)
  · exact good_sound (a := 11478) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_12

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 13065) sub' (by decide)
  · exact good_sound (a := 17169) (b := 12298) sub' (by decide)
  · exact good_sound (a := 17169) (b := 12300) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12296) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 12488) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12424) sub' (by decide)
  · exact good_sound (a := 3127) (b := 13064) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12808) sub' (by decide)
  · exact good_sound (a := 17169) (b := 13320) sub' (by decide)
  · exact good_sound (a := 17169) (b := 14348) sub' (by decide)
  · exact good_sound (a := 3127) (b := 12296) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3318) (b := 45833) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2292) (b := 28682) sub' (by decide)
  · exact good_sound (a := 24792) (b := 38951) sub' (by decide)
  · exact good_sound (a := 208) (b := 28682) sub' (by decide)
  · exact good_sound (a := 240) (b := 28682) sub' (by decide)
  · exact good_sound (a := 208) (b := 28682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 17360) (b := 38951) sub' (by decide)
  · exact good_sound (a := 17104) (b := 38951) sub' (by decide)
  · exact good_sound (a := 3316) (b := 28682) sub' (by decide)
  · exact good_sound (a := 2288) (b := 28682) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 24784) (b := 38951) sub' (by decide)
  · exact good_sound (a := 16592) (b := 38951) sub' (by decide)
  · exact good_sound (a := 32976) (b := 28682) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 785) (b := 28682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2869) (b := 28682) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 785) (b := 28682) sub' (by decide)
  · exact good_sound (a := 817) (b := 28682) sub' (by decide)
  · exact good_sound (a := 849) (b := 28682) sub' (by decide)
  · exact good_sound (a := 913) (b := 28682) sub' (by decide)
  · exact good_sound (a := 785) (b := 28682) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3893) (b := 28682) sub' (by decide)
  · exact good_sound (a := 2865) (b := 28682) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 33553) (b := 28682) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 45 (extend g_s1 14 2) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s1 14 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 44 (extend g_s11 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 43 (extend g_s11 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 42 (extend g_s11 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 41 (extend g_s11 7 11) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 7 15

private def g_s13 : Graph := extend g_s12 11 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 40 (extend g_s13 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 39 (extend g_s13 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 38 (extend g_s13 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 37 (extend g_s13 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 36 (extend g_s13 9 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 785) (b := 28874) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2869) (b := 28874) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_18
  · exact good_sound (a := 785) (b := 28874) sub' (by decide)
  · exact good_sound (a := 817) (b := 28874) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_19
  · exact sound deg 2 38 _ sub' cert_20
  · exact good_sound (a := 785) (b := 28874) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3893) (b := 28874) sub' (by decide)
  · exact good_sound (a := 2865) (b := 28874) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_21
  · exact sound deg 2 36 _ sub' cert_22
  · exact good_sound (a := 33553) (b := 28874) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32976) (b := 6151) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6150) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6406) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6660) sub' (by decide)
  · exact good_sound (a := 32976) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32976) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact node_13 deg sub'

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 44 _ sub' cert_14
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact good_sound (a := 208) (b := 38951) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_15
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3127) (b := 29640) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29384) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_16
  · exact sound deg 2 41 _ sub' cert_17
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact node_12 deg sub'

private def g_s14 : Graph := extend g_s1 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 35 (extend g_s14 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 43 (extend g_s14 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 34 (extend g_s14 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 33 (extend g_s14 7 11) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 7 15

private def g_s16 : Graph := extend g_s15 11 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 40 (extend g_s16 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 32 (extend g_s16 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 37 (extend g_s16 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 36 (extend g_s16 9 14) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 785) (b := 28810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2869) (b := 28810) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_27
  · exact good_sound (a := 785) (b := 28810) sub' (by decide)
  · exact good_sound (a := 817) (b := 28810) sub' (by decide)
  · exact good_sound (a := 849) (b := 28810) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_28
  · exact good_sound (a := 785) (b := 28810) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3893) (b := 28810) sub' (by decide)
  · exact good_sound (a := 2865) (b := 28810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_29
  · exact sound deg 2 36 _ sub' cert_30
  · exact good_sound (a := 33553) (b := 28810) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32976) (b := 6151) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6150) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6406) sub' (by decide)
  · exact good_sound (a := 32976) (b := 6660) sub' (by decide)
  · exact good_sound (a := 32976) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32976) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact node_16 deg sub'

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 35 _ sub' cert_23
  · exact good_sound (a := 3127) (b := 28808) sub' (by decide)
  · exact good_sound (a := 208) (b := 38951) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_24
  · exact good_sound (a := 3127) (b := 28872) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3127) (b := 29576) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29320) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_25
  · exact sound deg 2 33 _ sub' cert_26
  · exact good_sound (a := 3127) (b := 28808) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28808) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28808) sub' (by decide)
  · exact node_15 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 31 (extend g_s1 14 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 29 (extend g_s1 14 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 29449) sub' (by decide)
  · exact node_2 deg sub'
  · exact sound deg 2 45 _ sub' cert_13
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 3127) (b := 29448) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29192) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_31
  · exact sound deg 3 29 _ sub' cert_32
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 62217) sub' (by decide)

private def g_s17 : Graph := extend g_0 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 28 (extend g_s17 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 27 (extend g_s17 4 9) = true := by
  decide +kernel

private def g_s18 : Graph := extend g_s17 4 12

private def g_s19 : Graph := extend g_s18 9 6

private def g_s20 : Graph := extend g_s19 14 6

private def g_s21 : Graph := extend g_s20 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 3 24 (extend g_s21 15 6) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 849) (b := 38950) sub' (by decide)
  · exact good_sound (a := 849) (b := 38948) sub' (by decide)
  · exact good_sound (a := 3095) (b := 36904) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 849) (b := 38948) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_35
  · exact good_sound (a := 849) (b := 39078) sub' (by decide)
  · exact good_sound (a := 3095) (b := 37672) sub' (by decide)
  · exact good_sound (a := 3095) (b := 37416) sub' (by decide)
  · exact good_sound (a := 849) (b := 39972) sub' (by decide)
  · exact good_sound (a := 849) (b := 38948) sub' (by decide)
  · exact good_sound (a := 849) (b := 38948) sub' (by decide)
  · exact good_sound (a := 849) (b := 47140) sub' (by decide)
  · exact good_sound (a := 849) (b := 55332) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 23 (extend g_s20 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 22 (extend g_s20 11 9) = true := by
  decide +kernel

private def g_s22 : Graph := extend g_s20 11 15

private def g_s23 : Graph := extend g_s22 5 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 21 (extend g_s23 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 20 (extend g_s23 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 19 (extend g_s23 7 15) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 21 _ sub' cert_38
  · exact good_sound (a := 248) (b := 38919) sub' (by decide)
  · exact good_sound (a := 208) (b := 38919) sub' (by decide)
  · exact good_sound (a := 240) (b := 38919) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1087) (b := 5056) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4800) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_39
  · exact good_sound (a := 25631) (b := 6368) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4288) sub' (by decide)
  · exact good_sound (a := 1087) (b := 28864) sub' (by decide)
  · exact good_sound (a := 1087) (b := 20672) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_40

private theorem node_22 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36054) (b := 4905) sub' (by decide)
  · exact good_sound (a := 849) (b := 6182) sub' (by decide)
  · exact good_sound (a := 849) (b := 6180) sub' (by decide)
  · exact good_sound (a := 35863) (b := 4136) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact node_23 deg sub'
  · exact good_sound (a := 849) (b := 6310) sub' (by decide)
  · exact good_sound (a := 35863) (b := 4904) sub' (by decide)
  · exact good_sound (a := 35863) (b := 4648) sub' (by decide)
  · exact good_sound (a := 849) (b := 7204) sub' (by decide)
  · exact good_sound (a := 849) (b := 6180) sub' (by decide)
  · exact good_sound (a := 849) (b := 6180) sub' (by decide)
  · exact good_sound (a := 35863) (b := 12328) sub' (by decide)
  · exact good_sound (a := 35863) (b := 20520) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_20 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_21 deg sub'
  · exact good_sound (a := 849) (b := 6150) sub' (by decide)
  · exact good_sound (a := 849) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 849) (b := 6278) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_36
  · exact sound deg 2 22 _ sub' cert_37
  · exact good_sound (a := 849) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 849) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact node_22 deg sub'

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 29449) sub' (by decide)
  · exact good_sound (a := 849) (b := 28682) sub' (by decide)
  · exact good_sound (a := 849) (b := 28684) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_20 deg sub'
  · exact good_sound (a := 849) (b := 28810) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29448) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29192) sub' (by decide)
  · exact good_sound (a := 849) (b := 29704) sub' (by decide)
  · exact good_sound (a := 849) (b := 30732) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 62217) sub' (by decide)

private def g_s24 : Graph := extend g_s18 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 18 (extend g_s24 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 17 (extend g_s24 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 16 (extend g_s24 6 11) = true := by
  decide +kernel

private def g_s25 : Graph := extend g_s24 6 15

private def g_s26 : Graph := extend g_s25 5 6

private def g_s27 : Graph := extend g_s26 11 15

private def g_s28 : Graph := extend g_s27 14 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 3 13 (extend g_s28 15 7) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 913) (b := 36930) sub' (by decide)
  · exact good_sound (a := 913) (b := 38916) sub' (by decide)
  · exact good_sound (a := 3127) (b := 61512) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25631) (b := 36960) sub' (by decide)
  · exact good_sound (a := 1087) (b := 36928) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_44
  · exact good_sound (a := 1087) (b := 37696) sub' (by decide)
  · exact good_sound (a := 1087) (b := 37440) sub' (by decide)
  · exact good_sound (a := 913) (b := 37952) sub' (by decide)
  · exact good_sound (a := 1087) (b := 38976) sub' (by decide)
  · exact good_sound (a := 1087) (b := 36928) sub' (by decide)
  · exact good_sound (a := 1087) (b := 61504) sub' (by decide)
  · exact good_sound (a := 1087) (b := 53312) sub' (by decide)
  · exact absurd rfl hne

private theorem node_27 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 29449) sub' (by decide)
  · exact good_sound (a := 913) (b := 28682) sub' (by decide)
  · exact good_sound (a := 913) (b := 28684) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 32848) (b := 29577) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29448) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29192) sub' (by decide)
  · exact good_sound (a := 913) (b := 29704) sub' (by decide)
  · exact good_sound (a := 913) (b := 30732) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 62217) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32848) (b := 6151) sub' (by decide)
  · exact good_sound (a := 913) (b := 6150) sub' (by decide)
  · exact good_sound (a := 913) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact good_sound (a := 32848) (b := 6279) sub' (by decide)
  · exact good_sound (a := 32848) (b := 6406) sub' (by decide)
  · exact good_sound (a := 32848) (b := 6660) sub' (by decide)
  · exact good_sound (a := 913) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 913) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact node_27 deg sub'

private theorem node_25 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32848) (b := 6183) sub' (by decide)
  · exact good_sound (a := 913) (b := 6182) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 913) (b := 4140) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact node_26 deg sub'
  · exact good_sound (a := 32848) (b := 6311) sub' (by decide)
  · exact good_sound (a := 32848) (b := 6438) sub' (by decide)
  · exact good_sound (a := 32848) (b := 6692) sub' (by decide)
  · exact good_sound (a := 913) (b := 7204) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 913) (b := 12332) sub' (by decide)
  · exact good_sound (a := 913) (b := 20524) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_24 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 913) (b := 4162) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_41
  · exact good_sound (a := 24664) (b := 38951) sub' (by decide)
  · exact good_sound (a := 80) (b := 38951) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_42
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1087) (b := 4928) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4672) sub' (by decide)
  · exact good_sound (a := 913) (b := 5184) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_43
  · exact good_sound (a := 1087) (b := 4160) sub' (by decide)
  · exact good_sound (a := 24656) (b := 38951) sub' (by decide)
  · exact good_sound (a := 16464) (b := 38951) sub' (by decide)
  · exact node_25 deg sub'

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 785) (b := 4290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 829) (b := 4290) sub' (by decide)
  · exact good_sound (a := 825) (b := 4290) sub' (by decide)
  · exact good_sound (a := 785) (b := 4290) sub' (by decide)
  · exact good_sound (a := 817) (b := 4290) sub' (by decide)
  · exact node_19 deg sub'
  · exact node_24 deg sub'
  · exact good_sound (a := 785) (b := 4290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1853) (b := 4290) sub' (by decide)
  · exact good_sound (a := 2873) (b := 4290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9009) (b := 4290) sub' (by decide)
  · exact good_sound (a := 17169) (b := 4290) sub' (by decide)
  · exact good_sound (a := 33553) (b := 4290) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1086) (b := 4929) sub' (by decide)
  · exact good_sound (a := 60) (b := 4929) sub' (by decide)
  · exact good_sound (a := 56) (b := 4929) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 48) (b := 4929) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1214) (b := 4929) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_33
  · exact sound deg 2 27 _ sub' cert_34
  · exact good_sound (a := 1084) (b := 4929) sub' (by decide)
  · exact good_sound (a := 2104) (b := 4929) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 8240) (b := 4929) sub' (by decide)
  · exact good_sound (a := 16400) (b := 4929) sub' (by decide)
  · exact good_sound (a := 32784) (b := 4929) sub' (by decide)

private def g_s29 : Graph := extend g_0 12 7

private def g_s30 : Graph := extend g_s29 9 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 12 (extend g_s30 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 11 (extend g_s30 6 9) = true := by
  decide +kernel

private def g_s31 : Graph := extend g_s30 6 12

private def g_s32 : Graph := extend g_s31 14 7

private def g_s33 : Graph := extend g_s32 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 3 8 (extend g_s33 15 7) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 913) (b := 38950) sub' (by decide)
  · exact good_sound (a := 913) (b := 38948) sub' (by decide)
  · exact good_sound (a := 3095) (b := 36904) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 913) (b := 38948) sub' (by decide)
  · exact good_sound (a := 913) (b := 39012) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_47
  · exact good_sound (a := 3095) (b := 37672) sub' (by decide)
  · exact good_sound (a := 3095) (b := 37416) sub' (by decide)
  · exact good_sound (a := 913) (b := 39972) sub' (by decide)
  · exact good_sound (a := 913) (b := 38948) sub' (by decide)
  · exact good_sound (a := 913) (b := 38948) sub' (by decide)
  · exact good_sound (a := 913) (b := 47140) sub' (by decide)
  · exact good_sound (a := 913) (b := 55332) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 7 (extend g_s32 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 6 (extend g_s32 11 9) = true := by
  decide +kernel

private def g_s34 : Graph := extend g_s32 11 15

private def g_s35 : Graph := extend g_s34 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 5 (extend g_s35 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 4 (extend g_s35 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 3 (extend g_s35 7 15) = true := by
  decide +kernel

private theorem node_35 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 5 _ sub' cert_50
  · exact good_sound (a := 248) (b := 38919) sub' (by decide)
  · exact good_sound (a := 208) (b := 38919) sub' (by decide)
  · exact good_sound (a := 240) (b := 38919) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1087) (b := 4992) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4736) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_51
  · exact good_sound (a := 25631) (b := 6304) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4224) sub' (by decide)
  · exact good_sound (a := 1087) (b := 28800) sub' (by decide)
  · exact good_sound (a := 1087) (b := 20608) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_52

private theorem node_34 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 36054) (b := 4905) sub' (by decide)
  · exact good_sound (a := 913) (b := 6182) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 35863) (b := 4136) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 913) (b := 6244) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 35863) (b := 4904) sub' (by decide)
  · exact good_sound (a := 35863) (b := 4648) sub' (by decide)
  · exact good_sound (a := 913) (b := 7204) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 913) (b := 6180) sub' (by decide)
  · exact good_sound (a := 35863) (b := 12328) sub' (by decide)
  · exact good_sound (a := 35863) (b := 20520) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_32 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_33 deg sub'
  · exact good_sound (a := 913) (b := 6150) sub' (by decide)
  · exact good_sound (a := 913) (b := 6148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 913) (b := 6212) sub' (by decide)
  · exact good_sound (a := 3286) (b := 37673) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_48
  · exact sound deg 2 6 _ sub' cert_49
  · exact good_sound (a := 913) (b := 7172) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 913) (b := 6148) sub' (by decide)
  · exact good_sound (a := 27862) (b := 37673) sub' (by decide)
  · exact good_sound (a := 19670) (b := 37673) sub' (by decide)
  · exact node_34 deg sub'

private theorem node_31 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 29449) sub' (by decide)
  · exact good_sound (a := 913) (b := 28682) sub' (by decide)
  · exact good_sound (a := 913) (b := 28684) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3127) (b := 28744) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 3127) (b := 29448) sub' (by decide)
  · exact good_sound (a := 3127) (b := 29192) sub' (by decide)
  · exact good_sound (a := 913) (b := 29704) sub' (by decide)
  · exact good_sound (a := 913) (b := 30732) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact good_sound (a := 3127) (b := 28680) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 62217) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1150) (b := 4993) sub' (by decide)
  · exact good_sound (a := 124) (b := 4993) sub' (by decide)
  · exact good_sound (a := 120) (b := 4993) sub' (by decide)
  · exact good_sound (a := 80) (b := 4993) sub' (by decide)
  · exact good_sound (a := 112) (b := 4993) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 12 _ sub' cert_45
  · exact sound deg 2 11 _ sub' cert_46
  · exact good_sound (a := 1148) (b := 4993) sub' (by decide)
  · exact good_sound (a := 2168) (b := 4993) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 8304) (b := 4993) sub' (by decide)
  · exact good_sound (a := 16464) (b := 4993) sub' (by decide)
  · exact good_sound (a := 32848) (b := 4993) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 785) (b := 4226) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 829) (b := 4226) sub' (by decide)
  · exact good_sound (a := 825) (b := 4226) sub' (by decide)
  · exact good_sound (a := 785) (b := 4226) sub' (by decide)
  · exact good_sound (a := 817) (b := 4226) sub' (by decide)
  · exact good_sound (a := 849) (b := 4226) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 785) (b := 4226) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1853) (b := 4226) sub' (by decide)
  · exact good_sound (a := 2873) (b := 4226) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9009) (b := 4226) sub' (by decide)
  · exact good_sound (a := 17169) (b := 4226) sub' (by decide)
  · exact good_sound (a := 33553) (b := 4226) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 2 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 1 (extend g_0 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 0 (extend g_0 12 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1278) (b := 4865) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 25822) (b := 37665) sub' (by decide)
  · exact node_17 deg sub'
  · exact node_29 deg sub'
  · exact good_sound (a := 1087) (b := 4864) sub' (by decide)
  · exact good_sound (a := 1087) (b := 4608) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_53
  · exact good_sound (a := 25822) (b := 39713) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 1 _ sub' cert_54
  · exact sound deg 2 0 _ sub' cert_55
  · exact good_sound (a := 1278) (b := 37633) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30158

theorem PEqualNP.Outside.L_lib_30158 :
  let N : List (List ℕ) := [[1, 8], [10, 12], [3, 11], [5, 13], [0, 6], [4, 15], [0, 7], [0, 1], [1, 9], [1, 12], [2, 12], [3, 5], [2, 3], [5, 14], [4, 5], [0, 4]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30158.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
