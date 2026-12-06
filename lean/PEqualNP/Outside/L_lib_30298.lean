import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30298

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 12], [3, 6], [6, 7], [7, 14], [0, 1], [4, 7], [0, 8], [0, 5], [1, 10], [2, 11], [1, 2], [2, 13], [2, 3], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 5 ∧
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
  a.testBit 4 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 66, 2, 0, 25, 66, 0, 0, 67, 37, 49, 68, 66, 66, 69]), (7, [0, 70, 71, 70, 72, 70, 73, 0, 0, 74, 75, 76, 70, 70, 77]), (7, [0, 70, 3, 70, 72, 70, 73, 0, 0, 9, 13, 78, 70, 70, 77]), (11, [79, 0, 0, 4, 79, 80, 81, 79, 82, 79, 79, 0, 7, 8, 83]), (8, [0, 84, 85, 5, 86, 0, 87, 86, 0, 88, 89, 90, 91, 92, 93]), (2, [94, 95, 0, 0, 6, 95, 0, 96, 97, 94, 94, 94, 95, 95, 98]), (6, [99, 99, 100, 99, 0, 99, 0, 0, 101, 99, 99, 99, 99, 99, 102]), (13, [103, 104, 0, 0, 103, 104, 105, 103, 106, 103, 103, 107, 104, 0, 108]), (13, [109, 104, 0, 0, 109, 104, 110, 109, 106, 109, 109, 107, 104, 0, 108]), (0, [0, 0, 111, 10, 112, 113, 114, 112, 115, 0, 116, 117, 11, 12, 118]), (13, [119, 120, 0, 0, 121, 120, 122, 121, 123, 124, 125, 126, 120, 0, 127]), (1, [128, 0, 0, 129, 130, 131, 132, 130, 133, 134, 135, 136, 0, 137, 138]), (12, [139, 140, 0, 141, 142, 140, 143, 142, 144, 145, 146, 147, 0, 0, 148]), (8, [0, 14, 85, 15, 86, 0, 87, 86, 0, 88, 89, 90, 18, 22, 93]), (11, [79, 0, 0, 84, 79, 149, 81, 79, 82, 79, 79, 0, 150, 151, 83]), (13, [152, 104, 0, 0, 16, 104, 153, 154, 106, 152, 152, 107, 104, 0, 108]), (9, [155, 0, 156, 156, 155, 157, 158, 155, 159, 0, 0, 17, 160, 161, 162]), (10, [163, 164, 0, 165, 166, 167, 168, 166, 169, 163, 0, 0, 170, 171, 172]), (1, [173, 0, 0, 174, 19, 131, 175, 176, 133, 173, 173, 136, 0, 177, 138]), (5, [0, 0, 178, 178, 20, 0, 179, 179, 180, 181, 182, 183, 184, 185, 186]), (9, [155, 0, 187, 187, 155, 188, 158, 155, 159, 0, 0, 21, 189, 190, 162]), (10, [163, 191, 0, 165, 166, 192, 168, 166, 169, 163, 0, 0, 165, 165, 172]), (12, [193, 140, 0, 194, 23, 140, 195, 196, 144, 193, 193, 147, 0, 0, 148]), (9, [155, 0, 197, 197, 155, 198, 158, 155, 159, 0, 0, 24, 199, 200, 162]), (10, [163, 201, 0, 165, 166, 202, 168, 166, 169, 163, 0, 0, 203, 165, 172]), (8, [0, 204, 85, 205, 206, 0, 207, 26, 0, 88, 89, 208, 209, 210, 206]), (14, [211, 212, 213, 214, 215, 27, 216, 0, 0, 217, 218, 219, 220, 221, 0]), (6, [222, 222, 222, 222, 0, 222, 0, 0, 28, 222, 222, 222, 222, 222, 223]), (2, [224, 224, 0, 0, 225, 224, 0, 225, 29, 224, 224, 224, 224, 224, 226]), (11, [227, 0, 0, 228, 229, 227, 230, 229, 30, 227, 227, 0, 231, 232, 233]), (4, [234, 235, 236, 237, 0, 31, 238, 0, 34, 239, 240, 241, 242, 243, 0]), (7, [0, 244, 245, 246, 247, 248, 249, 0, 0, 32, 33, 250, 251, 252, 253])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 254, 255, 256, 257, 258, 256, 259, 0, 260, 261, 262, 263, 264]), (9, [265, 0, 266, 267, 268, 265, 269, 268, 270, 0, 0, 271, 272, 273, 274]), (7, [0, 244, 245, 246, 247, 275, 249, 0, 0, 35, 36, 250, 251, 252, 253]), (0, [0, 0, 254, 255, 256, 257, 258, 256, 259, 0, 260, 261, 262, 263, 264]), (9, [265, 0, 266, 267, 268, 265, 269, 268, 270, 0, 0, 271, 272, 273, 274]), (7, [0, 70, 71, 70, 72, 70, 73, 0, 0, 38, 75, 76, 70, 70, 77]), (0, [0, 0, 276, 39, 277, 113, 278, 277, 279, 0, 280, 281, 42, 45, 282]), (8, [0, 283, 284, 40, 86, 0, 87, 86, 0, 285, 286, 287, 288, 289, 93]), (2, [94, 290, 0, 0, 41, 290, 0, 291, 292, 293, 294, 295, 290, 290, 296]), (6, [297, 298, 298, 299, 0, 298, 0, 0, 255, 300, 301, 302, 298, 298, 303]), (1, [128, 0, 0, 304, 43, 131, 44, 305, 133, 134, 135, 136, 0, 306, 138]), (6, [307, 308, 308, 307, 0, 308, 0, 0, 262, 309, 310, 311, 307, 307, 312]), (2, [313, 314, 0, 0, 315, 314, 0, 316, 317, 318, 319, 320, 313, 313, 321]), (8, [0, 322, 284, 46, 86, 0, 87, 86, 0, 323, 286, 287, 324, 47, 93]), (12, [325, 140, 0, 326, 327, 140, 328, 329, 144, 145, 146, 147, 0, 0, 148]), (11, [330, 0, 0, 331, 332, 330, 48, 333, 332, 330, 330, 0, 334, 332, 332]), (2, [335, 336, 0, 0, 337, 336, 0, 338, 230, 339, 340, 341, 336, 336, 342]), (7, [0, 70, 71, 70, 72, 70, 73, 0, 0, 50, 54, 78, 70, 70, 77]), (0, [0, 0, 343, 51, 344, 113, 345, 344, 346, 0, 116, 117, 52, 53, 347]), (13, [119, 120, 0, 0, 348, 120, 349, 348, 123, 124, 125, 126, 120, 0, 127]), (1, [128, 0, 0, 350, 351, 131, 352, 351, 133, 134, 135, 136, 0, 353, 138]), (12, [139, 140, 0, 354, 355, 140, 356, 355, 144, 145, 146, 147, 0, 0, 148]), (8, [0, 55, 284, 57, 86, 0, 87, 86, 0, 88, 89, 90, 60, 64, 93]), (9, [357, 0, 358, 359, 357, 360, 361, 357, 362, 0, 0, 56, 363, 364, 365]), (11, [366, 0, 0, 367, 366, 149, 368, 366, 369, 366, 149, 0, 370, 371, 372]), (11, [373, 0, 0, 374, 374, 373, 58, 375, 374, 373, 373, 0, 376, 377, 374]), (2, [94, 336, 0, 0, 59, 336, 0, 378, 230, 94, 94, 94, 336, 336, 342]), (6, [297, 299, 297, 299, 0, 299, 0, 0, 225, 297, 297, 379, 299, 299, 380]), (1, [173, 0, 0, 381, 61, 131, 382, 383, 133, 173, 173, 136, 0, 384, 138]), (5, [0, 0, 182, 182, 62, 0, 179, 179, 385, 181, 182, 182, 386, 387, 388]), (11, [389, 0, 0, 390, 376, 389, 63, 391, 376, 389, 389, 0, 376, 392, 376]), (2, [393, 336, 0, 0, 394, 336, 0, 395, 230, 393, 393, 393, 336, 336, 342])]
private def br_2 : List (Nat × List Nat) := [(11, [330, 0, 0, 331, 377, 330, 65, 333, 377, 330, 330, 0, 376, 377, 377]), (2, [335, 336, 0, 0, 337, 336, 0, 396, 230, 335, 335, 335, 336, 336, 342])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(1749, 12330), (1749, 12586), (1749, 14378), (1749, 28970), (18261, 12458), (212, 15915), (144, 15919), (208, 15919), (1748, 12331), (1236, 12843), (2260, 12843), (16528, 15919), (18261, 14506), (3729, 12334), (156, 3617), (3793, 12334), (3985, 12334), (20113, 12334), (16726, 3753), (16724, 16043), (400, 15919), (464, 15919), (18260, 12459), (17748, 12971), (18772, 12971), (20820, 3753), (24916, 3753), (16784, 15919), (408, 15911), (3737, 12326), (20313, 12454), (3737, 12582)]
private def lf_1 : List (Nat × Nat) := [(3737, 28966), (148, 15979), (3737, 12390), (148, 16235), (148, 32619), (16017, 46), (1693, 12322), (16081, 46), (1693, 12578), (1693, 14370), (1693, 28962), (11921, 4142), (11985, 4142), (16725, 16042), (145, 12334), (670, 33), (209, 12334), (401, 12334), (17749, 12970), (18773, 12970), (16529, 12334), (1692, 12323), (153, 12322), (12946, 45), (13010, 45), (153, 12578), (153, 15906), (153, 15394), (153, 14370), (153, 28962), (1692, 35), (20821, 3754)]
private def lf_2 : List (Nat × Nat) := [(658, 12333), (1693, 34), (722, 12333), (1693, 290), (4253, 3618), (4253, 3106), (1693, 2082), (20821, 11946), (1693, 16674), (1692, 4131), (1693, 4130), (24917, 7850), (4754, 8237), (4818, 8237), (1693, 4386), (8345, 7714), (8345, 7202), (1693, 6178), (1693, 20770), (414, 3617), (16726, 16041), (16726, 11945), (408, 15907), (16668, 16099), (16668, 16035), (657, 12334), (15506, 557), (408, 545), (721, 12334), (913, 12334), (12945, 46), (8849, 4142)]
private def lf_3 : List (Nat × Nat) := [(17041, 12334), (1681, 12334), (13458, 2605), (19285, 13482), (1168, 14895), (408, 1569), (1745, 12334), (1937, 12334), (13969, 46), (9873, 4142), (18065, 12334), (4508, 3619), (20820, 3755), (20764, 3811), (20764, 3747), (20820, 11947), (147, 44), (16659, 3308), (147, 12588), (147, 3628), (147, 3116), (147, 2092), (147, 12332), (147, 8236), (147, 28972), (3218, 557), (4508, 545), (3218, 12845), (3218, 8749), (1170, 2605), (4508, 1569), (8600, 7715)]
private def lf_4 : List (Nat × Nat) := [(24916, 7851), (24860, 7907), (24860, 7843), (7314, 557), (8600, 545), (4753, 46), (7314, 8749), (5266, 2605), (8600, 1569), (5777, 46), (28954, 3813), (16664, 16103), (16656, 16111), (16720, 16047), (31002, 1765), (28952, 3815), (24856, 7911), (18005, 12714), (28698, 4069), (16468, 16299), (16408, 16359), (16400, 16367), (16464, 16303), (18004, 12715), (17492, 13227), (30746, 2021), (28696, 4071), (24600, 8167), (400, 15983), (400, 32367), (400, 15911), (1685, 12650)]
private def lf_5 : List (Nat × Nat) := [(400, 32295), (400, 3617), (3737, 12646), (3729, 12654), (3793, 12582), (16025, 358), (11929, 4454), (400, 20001), (1621, 12714), (30, 4001), (28, 4001), (24, 16359), (80, 16303), (1620, 12715), (1108, 13227), (14362, 2021), (4124, 4001), (8216, 8167), (158, 3873), (156, 3873), (152, 16231), (144, 16239), (18197, 12522), (208, 16167), (14490, 1893), (4252, 3873), (8344, 8039), (16528, 16239), (12954, 357), (153, 12646), (145, 12654), (400, 33)]
private def lf_6 : List (Nat × Nat) := [(209, 12582), (670, 289), (670, 3361), (670, 2337), (12441, 358), (8345, 4454), (400, 16417), (400, 545), (15514, 869), (665, 12646), (657, 12654), (721, 12582), (1180, 801), (1180, 2849), (12953, 358), (8857, 4454), (400, 16929), (1813, 12522), (213, 15914), (145, 15918), (209, 15918), (401, 15918), (1237, 12842), (2261, 12842), (16529, 15918), (16726, 169), (468, 15915), (17238, 169), (1492, 12843), (2516, 12843), (20820, 169), (24916, 169)]
private def lf_7 : List (Nat × Nat) := [(153, 12326), (16729, 16038), (153, 12582), (153, 15910), (153, 15398), (153, 14374), (153, 28966), (408, 15975), (153, 12390), (1685, 12394), (153, 15974), (153, 15462), (153, 14438), (153, 29030), (4309, 3626), (20821, 3746), (4309, 11818), (658, 12397), (12441, 102), (12441, 3686), (12441, 3174), (12441, 2150), (12441, 16742), (722, 12325), (12441, 38), (20757, 3810), (29017, 3750), (12441, 294), (12441, 3622), (12441, 3110), (12441, 2086), (12441, 16678)]
private def lf_8 : List (Nat × Nat) := [(16726, 8361), (17238, 8361), (20820, 8361), (408, 7715), (8405, 7722), (21274, 8421), (18204, 4323), (24917, 7842), (8600, 3617), (8660, 3625), (28440, 4327), (24916, 3745), (32536, 231), (8600, 7719), (3793, 12326), (24852, 3809), (24921, 7846), (8345, 7718), (8345, 7206), (8345, 6182), (3793, 28966), (213, 15402), (145, 15406), (209, 15406), (401, 15406), (16529, 15406), (12946, 3117), (13010, 3117), (4309, 3114), (658, 15405), (722, 15405), (4309, 11306)]
private def lf_9 : List (Nat × Nat) := [(8405, 7210), (4754, 11309), (4818, 11309), (657, 15406), (725, 15402), (16726, 681), (414, 545), (721, 15406), (913, 15406), (16726, 12969), (16726, 8873), (17041, 15406), (2705, 13358), (470, 3625), (2769, 13358), (2961, 13358), (470, 15913), (470, 11817), (19089, 13358), (408, 3617), (19736, 13031), (16728, 3745), (32024, 743), (27928, 4839), (16728, 16039), (1685, 14442), (1685, 29034), (4564, 3627), (21788, 739), (20820, 3747), (4564, 11819), (147, 15660)]
private def lf_10 : List (Nat × Nat) := [(147, 15404), (147, 11308), (147, 32044), (4508, 3617), (4564, 3625), (20820, 3745), (4564, 11817), (12696, 3623), (20756, 3809), (29016, 3751), (24920, 7847)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 66 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 66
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
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_s1 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 9 (extend g_s1 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 13 (extend g_s1 7 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 144) (b := 15919) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 208) (b := 15919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 9 _ sub' cert_2
  · exact sound deg 6 13 _ sub' cert_3
  · exact good_sound (a := 18261) (b := 14506) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 16528) (b := 15919) sub' (by decide)

private def g_s2 : Graph := extend g_0 3 4

private def g_s3 : Graph := extend g_s2 8 7

private def g_s4 : Graph := extend g_s3 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 28 (extend g_s4 6 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 28 _ sub' cert_4
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 15983) sub' (by decide)
  · exact good_sound (a := 400) (b := 32367) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18005) (b := 12714) sub' (by decide)
  · exact good_sound (a := 28698) (b := 4069) sub' (by decide)
  · exact good_sound (a := 16468) (b := 16299) sub' (by decide)
  · exact good_sound (a := 16408) (b := 16359) sub' (by decide)
  · exact good_sound (a := 16400) (b := 16367) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 16464) (b := 16303) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18004) (b := 12715) sub' (by decide)
  · exact good_sound (a := 17492) (b := 13227) sub' (by decide)
  · exact good_sound (a := 30746) (b := 2021) sub' (by decide)
  · exact good_sound (a := 28696) (b := 4071) sub' (by decide)
  · exact good_sound (a := 24600) (b := 8167) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 28954) (b := 3813) sub' (by decide)
  · exact good_sound (a := 16724) (b := 16043) sub' (by decide)
  · exact good_sound (a := 16664) (b := 16103) sub' (by decide)
  · exact good_sound (a := 16656) (b := 16111) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16720) (b := 16047) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 18260) (b := 12459) sub' (by decide)
  · exact good_sound (a := 17748) (b := 12971) sub' (by decide)
  · exact good_sound (a := 31002) (b := 1765) sub' (by decide)
  · exact good_sound (a := 28952) (b := 3815) sub' (by decide)
  · exact good_sound (a := 24856) (b := 7911) sub' (by decide)
  · exact good_sound (a := 16656) (b := 16111) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 37 (extend g_0 3 9) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 3 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 50 (extend g_s5 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 54 (extend g_s5 7 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 212) (b := 15915) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 144) (b := 15919) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 208) (b := 15919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 50 _ sub' cert_6
  · exact sound deg 6 54 _ sub' cert_7
  · exact good_sound (a := 18261) (b := 14506) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 18261) (b := 12458) sub' (by decide)
  · exact good_sound (a := 16528) (b := 15919) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 1749) (b := 12330) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 1749) (b := 12330) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1749) (b := 12586) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_5
  · exact node_5 deg sub'
  · exact good_sound (a := 1749) (b := 14378) sub' (by decide)
  · exact good_sound (a := 1749) (b := 12330) sub' (by decide)
  · exact good_sound (a := 1749) (b := 12330) sub' (by decide)
  · exact good_sound (a := 1749) (b := 28970) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30298

theorem PEqualNP.Outside.L_lib_30298 : let N : List (List ℕ) := [[1, 9], [2, 12], [3, 6], [6, 7], [7, 14], [0, 1], [4, 7], [0, 8], [0, 5], [1, 10], [2, 11], [1, 2], [2, 13], [2, 3], [7, 8]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30298.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
