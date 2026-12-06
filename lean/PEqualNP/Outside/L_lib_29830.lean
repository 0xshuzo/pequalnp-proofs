import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29830

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [0, 82, 1, 83, 41, 84, 0, 85, 86, 57, 87, 0, 88]), (8, [89, 0, 0, 90, 2, 91, 18, 89, 0, 32, 92, 89, 39]), (5, [3, 93, 94, 94, 8, 0, 0, 95, 9, 96, 94, 0, 97]), (9, [98, 99, 100, 0, 0, 101, 102, 103, 104, 0, 105, 4, 106]), (10, [5, 107, 108, 108, 0, 0, 109, 110, 111, 112, 0, 113, 114]), (1, [6, 0, 0, 0, 115, 116, 117, 118, 119, 120, 7, 117, 117]), (12, [0, 0, 121, 121, 121, 121, 122, 123, 124, 125, 126, 122, 0]), (3, [127, 128, 129, 0, 0, 130, 131, 132, 133, 134, 0, 135, 136]), (10, [137, 107, 108, 108, 0, 0, 109, 110, 137, 112, 0, 137, 114]), (9, [138, 99, 100, 0, 0, 139, 102, 103, 104, 0, 140, 10, 106]), (10, [141, 107, 108, 108, 0, 0, 109, 110, 11, 112, 0, 141, 114]), (0, [0, 12, 15, 142, 143, 144, 145, 0, 0, 146, 147, 145, 145]), (1, [148, 0, 0, 0, 149, 150, 148, 148, 13, 151, 14, 148, 148]), (12, [0, 0, 121, 121, 121, 121, 152, 123, 153, 154, 126, 152, 0]), (3, [155, 128, 129, 0, 0, 156, 131, 132, 133, 134, 0, 157, 136]), (1, [148, 0, 0, 0, 149, 150, 148, 148, 16, 151, 17, 148, 148]), (12, [0, 0, 121, 121, 121, 121, 152, 123, 153, 154, 126, 152, 0]), (3, [158, 128, 129, 0, 0, 156, 131, 132, 133, 134, 0, 157, 136]), (4, [159, 160, 161, 161, 0, 0, 0, 162, 163, 164, 165, 19, 166]), (5, [20, 167, 168, 168, 168, 0, 0, 169, 24, 170, 171, 0, 172]), (10, [21, 173, 174, 174, 0, 0, 113, 175, 111, 176, 0, 113, 177]), (1, [22, 0, 0, 0, 115, 116, 117, 118, 119, 178, 23, 117, 117]), (12, [0, 0, 121, 121, 121, 121, 122, 123, 179, 180, 126, 122, 0]), (3, [127, 181, 129, 0, 0, 130, 135, 132, 133, 134, 0, 135, 182]), (10, [141, 173, 174, 174, 0, 0, 141, 175, 25, 176, 0, 141, 177]), (0, [0, 26, 29, 142, 143, 144, 145, 0, 0, 183, 147, 145, 145]), (1, [148, 0, 0, 0, 149, 150, 148, 148, 27, 184, 28, 148, 148]), (12, [0, 0, 121, 121, 121, 121, 152, 123, 153, 180, 126, 152, 0]), (3, [155, 181, 129, 0, 0, 156, 157, 132, 133, 134, 0, 157, 182]), (1, [148, 0, 0, 0, 149, 150, 148, 148, 30, 184, 31, 148, 148]), (12, [0, 0, 121, 121, 121, 121, 152, 123, 153, 180, 126, 152, 0]), (3, [158, 181, 129, 0, 0, 156, 157, 132, 133, 134, 0, 157, 182])]
private def br_1 : List (Nat × List Nat) := [(2, [185, 186, 0, 0, 187, 33, 188, 189, 190, 0, 34, 35, 191]), (10, [192, 193, 194, 194, 0, 0, 195, 196, 192, 192, 0, 192, 197]), (3, [198, 199, 200, 0, 0, 201, 202, 203, 198, 198, 0, 198, 204]), (9, [205, 36, 100, 0, 0, 206, 37, 205, 205, 0, 207, 205, 38]), (12, [0, 0, 208, 209, 210, 211, 212, 213, 153, 208, 214, 212, 0]), (4, [215, 216, 217, 217, 0, 0, 0, 218, 215, 215, 219, 215, 220]), (6, [0, 221, 222, 222, 222, 223, 0, 224, 225, 226, 227, 228, 0]), (6, [0, 229, 230, 230, 230, 231, 0, 232, 225, 233, 234, 40, 0]), (5, [235, 167, 168, 168, 168, 0, 0, 169, 236, 170, 171, 0, 237]), (10, [238, 239, 240, 240, 0, 0, 241, 242, 243, 244, 0, 42, 245]), (3, [246, 247, 248, 0, 0, 43, 249, 250, 251, 252, 0, 50, 253]), (12, [0, 0, 254, 44, 254, 254, 254, 255, 256, 254, 257, 49, 0]), (4, [159, 258, 259, 45, 0, 0, 0, 260, 163, 261, 262, 263, 48]), (9, [98, 209, 100, 0, 0, 264, 265, 103, 104, 0, 266, 46, 267]), (1, [268, 0, 0, 0, 47, 269, 268, 268, 268, 270, 271, 268, 268]), (5, [272, 273, 274, 274, 137, 0, 0, 275, 276, 277, 278, 0, 279]), (1, [280, 0, 0, 0, 281, 282, 280, 280, 280, 283, 284, 280, 281]), (4, [285, 286, 287, 287, 0, 0, 0, 288, 289, 290, 291, 292, 293]), (12, [0, 0, 254, 51, 254, 254, 254, 255, 256, 254, 294, 56, 0]), (4, [159, 258, 259, 52, 0, 0, 0, 260, 163, 295, 296, 297, 55]), (9, [98, 209, 100, 0, 0, 264, 265, 103, 104, 0, 266, 53, 267]), (1, [268, 0, 0, 0, 54, 269, 268, 268, 268, 270, 271, 268, 268]), (5, [298, 273, 278, 278, 137, 0, 0, 299, 300, 301, 278, 0, 302]), (1, [280, 0, 0, 0, 303, 282, 280, 280, 280, 304, 284, 280, 303]), (4, [285, 286, 287, 287, 0, 0, 0, 288, 289, 290, 291, 305, 306]), (10, [307, 308, 309, 309, 0, 0, 310, 311, 312, 58, 0, 64, 313]), (8, [89, 0, 0, 90, 112, 91, 176, 89, 0, 59, 92, 89, 176]), (1, [314, 0, 0, 0, 315, 316, 314, 314, 314, 60, 62, 314, 314]), (9, [205, 317, 100, 0, 0, 318, 61, 319, 320, 0, 321, 322, 323]), (4, [324, 216, 270, 270, 0, 0, 0, 325, 326, 327, 328, 327, 220]), (9, [205, 329, 100, 0, 0, 318, 63, 330, 331, 0, 321, 322, 332]), (4, [333, 216, 334, 334, 0, 0, 0, 335, 336, 337, 219, 327, 220])]
private def br_2 : List (Nat × List Nat) := [(2, [338, 339, 0, 0, 340, 341, 342, 189, 343, 0, 65, 66, 344]), (3, [345, 346, 347, 0, 0, 348, 349, 350, 351, 352, 0, 352, 353]), (9, [98, 67, 100, 0, 0, 318, 68, 103, 104, 0, 321, 322, 81]), (12, [0, 0, 254, 209, 210, 211, 212, 255, 256, 254, 214, 212, 0]), (3, [345, 346, 347, 0, 0, 69, 349, 350, 351, 74, 0, 76, 353]), (12, [0, 0, 254, 70, 254, 254, 254, 255, 256, 254, 257, 73, 0]), (4, [159, 258, 259, 71, 0, 0, 0, 260, 163, 261, 354, 261, 72]), (8, [217, 0, 0, 355, 356, 357, 217, 217, 0, 217, 358, 217, 217]), (1, [359, 0, 0, 0, 283, 360, 359, 359, 359, 359, 361, 359, 283]), (4, [362, 363, 364, 364, 0, 0, 0, 365, 366, 290, 367, 368, 369]), (1, [370, 0, 0, 0, 371, 372, 370, 370, 370, 75, 134, 370, 370]), (4, [324, 373, 270, 270, 0, 0, 0, 325, 326, 327, 328, 327, 304]), (12, [0, 0, 254, 77, 254, 254, 254, 255, 256, 254, 294, 80, 0]), (4, [159, 258, 259, 78, 0, 0, 0, 260, 163, 295, 296, 295, 79]), (8, [217, 0, 0, 355, 356, 357, 217, 217, 0, 217, 358, 217, 217]), (1, [359, 0, 0, 0, 304, 360, 359, 359, 359, 359, 361, 359, 304]), (4, [362, 363, 364, 364, 0, 0, 0, 365, 366, 290, 367, 327, 374]), (6, [0, 375, 226, 376, 226, 377, 0, 378, 379, 226, 380, 228, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(725, 3114), (725, 3112), (221, 2080), (853, 3242), (725, 3370), (221, 3104), (725, 7210), (4222, 2433), (4694, 3497), (4190, 2465), (4190, 3489), (1070, 6609), (1068, 6609), (1196, 6481), (1580, 6609), (5166, 2513), (645, 7290), (518, 6641), (516, 7675), (677, 7258), (4678, 2481), (644, 7547), (772, 7419), (1701, 6234), (4614, 2545), (1038, 6641), (1036, 6641), (5198, 2481), (1164, 6513), (693, 7498), (1548, 6641), (693, 7242)]
private def lf_1 : List (Nat × Nat) := [(5134, 2545), (1165, 6258), (1165, 6242), (189, 6210), (317, 6338), (189, 6466), (189, 6722), (4220, 2435), (189, 6208), (4348, 2307), (4476, 2179), (189, 6720), (5244, 2435), (141, 7282), (14, 6641), (12, 7667), (173, 7250), (4174, 2481), (140, 7539), (268, 7411), (524, 7667), (693, 6218), (4110, 2545), (564, 7627), (645, 7546), (804, 7387), (1828, 6363), (820, 7371), (4694, 3113), (1292, 6257), (4190, 2081), (316, 6209)]
private def lf_2 : List (Nat × Nat) := [(316, 6721), (4190, 3105), (316, 6339), (1292, 6387), (1292, 6371), (316, 6851), (316, 6208), (4948, 3243), (316, 6720), (141, 7538), (300, 7379), (820, 6347), (13, 7538), (661, 7274), (30, 6593), (28, 6593), (156, 6465), (788, 7403), (540, 6593), (1052, 6593), (4126, 2497), (62, 6593), (60, 6593), (188, 6465), (572, 6593), (1084, 6593), (4158, 2497), (1038, 6593), (1036, 6593), (1164, 6465), (1548, 6593), (5134, 2497)]
private def lf_3 : List (Nat × Nat) := [(1165, 6770), (189, 6464), (4732, 2435), (14, 6593), (4110, 2497), (1292, 6769), (1292, 6899), (133, 7290), (6, 8185), (4182, 4009), (4166, 4025), (132, 8059), (260, 7419), (4102, 4089), (4198, 3977), (1038, 7153), (1036, 7153), (5198, 2993), (1164, 7025), (5134, 3057), (5238, 2953), (14, 7153), (12, 7153), (5206, 2985), (4174, 2993), (140, 7025), (4110, 3057), (4222, 2945), (4190, 2977), (4190, 4001), (4692, 3499), (518, 7288)]
private def lf_4 : List (Nat × Nat) := [(518, 6256), (518, 6240), (518, 6208), (4820, 3371), (518, 7280), (5230, 2961), (30, 7105), (28, 7105), (156, 6977), (1052, 7105), (4126, 3009), (126, 7041), (92, 7041), (124, 7041), (252, 6913), (852, 3243), (596, 3499), (1148, 7041), (4614, 2112), (126, 6529), (92, 6529), (124, 6529), (252, 6401), (636, 6529), (1148, 6529), (189, 2112), (316, 2112), (4158, 2112), (1165, 2096), (1038, 2096), (1036, 2096), (1229, 2096)]
private def lf_5 : List (Nat × Nat) := [(1164, 2096), (1292, 2096), (1548, 2096), (5134, 2096), (141, 2096), (14, 2096), (12, 2096), (205, 2096), (140, 2096), (268, 2096), (524, 2096), (4110, 2096), (4724, 3467), (4852, 3339), (4980, 3211), (5716, 2475), (534, 7272), (532, 7659), (660, 7531), (4204, 2576), (4204, 3088), (4204, 2064), (741, 3096), (709, 3128), (1765, 2072), (4614, 3128), (28, 6595), (28, 6627), (28, 7107), (28, 7651), (173, 6226), (566, 7240)]
private def lf_6 : List (Nat × Nat) := [(44, 6611), (172, 6483), (300, 6355), (556, 6611), (1068, 6611), (4140, 2515), (4124, 2499), (237, 6162), (4124, 2531), (237, 6674), (4124, 3555), (157, 6208), (30, 6208), (28, 6208), (156, 6208), (284, 6208), (540, 6208), (1052, 6208), (237, 2064), (237, 6160), (5748, 2443), (5228, 2576), (1556, 6603), (5228, 2064), (1197, 6226), (1196, 6483), (1324, 6355), (1580, 6611), (5164, 2515), (1261, 6162), (1261, 6674), (1261, 2064)]
private def lf_7 : List (Nat × Nat) := [(1261, 6160), (1165, 2608), (1038, 2608), (1036, 2608), (1229, 2608), (1164, 2608), (1292, 2608), (5134, 2608), (1548, 6595), (1548, 6643), (1548, 6627), (253, 2562), (221, 2592), (381, 2690), (253, 2818), (253, 3584), (253, 2560), (253, 6658), (157, 6722), (156, 6979), (284, 6851), (1261, 2576), (1052, 7107), (253, 3586), (381, 3714), (253, 3842), (253, 7682), (157, 7778), (28, 8163), (156, 8035), (284, 7907), (540, 7651)]
private def lf_8 : List (Nat × Nat) := [(133, 7802), (6, 3640), (245, 3592), (229, 3592), (197, 3640), (260, 7931), (4102, 3640), (141, 2608), (14, 2608), (12, 2608), (1237, 2600), (205, 2608), (140, 2608), (268, 2608), (1269, 2568), (4110, 2608), (4204, 3600), (4726, 3465), (4678, 3513), (28, 7137), (28, 8161), (4124, 3011), (4124, 3043), (4124, 4067), (157, 6720), (30, 6720), (28, 6720), (156, 6720), (284, 6720), (1052, 6720), (237, 2576), (237, 6672)]
private def lf_9 : List (Nat × Nat) := [(524, 6595), (524, 6643), (524, 6627), (1261, 2578), (1261, 6672), (4741, 3194), (4614, 3192), (628, 3467), (756, 3339), (884, 3211), (4614, 3184)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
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

private def g_s2 : Graph := extend g_s1 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 8 (extend g_s2 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 9 (extend g_s2 5 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 1070) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1068) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1068) (b := 6609) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1196) (b := 6481) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_2
  · exact good_sound (a := 1580) (b := 6609) sub' (by decide)
  · exact good_sound (a := 1068) (b := 6609) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5166) (b := 2513) sub' (by decide)

private def g_s3 : Graph := extend g_s1 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 19 (extend g_s3 4 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 661) (b := 7274) sub' (by decide)
  · exact good_sound (a := 30) (b := 6593) sub' (by decide)
  · exact good_sound (a := 28) (b := 6593) sub' (by decide)
  · exact good_sound (a := 28) (b := 6593) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 156) (b := 6465) sub' (by decide)
  · exact good_sound (a := 788) (b := 7403) sub' (by decide)
  · exact good_sound (a := 540) (b := 6593) sub' (by decide)
  · exact good_sound (a := 1052) (b := 6593) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_3
  · exact good_sound (a := 4126) (b := 2497) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 32 (extend g_s1 8 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 39 (extend g_s1 8 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4222) (b := 2433) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4694) (b := 3497) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4190) (b := 2465) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4222) (b := 2433) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 32 _ sub' cert_4
  · exact good_sound (a := 4190) (b := 3489) sub' (by decide)
  · exact good_sound (a := 4222) (b := 2433) sub' (by decide)
  · exact sound deg 3 39 _ sub' cert_5

private def g_s4 : Graph := extend g_0 11 4

private def g_s5 : Graph := extend g_s4 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 43 (extend g_s5 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 50 (extend g_s5 3 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141) (b := 2096) sub' (by decide)
  · exact good_sound (a := 14) (b := 2096) sub' (by decide)
  · exact good_sound (a := 12) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 43 _ sub' cert_6
  · exact good_sound (a := 205) (b := 2096) sub' (by decide)
  · exact good_sound (a := 140) (b := 2096) sub' (by decide)
  · exact good_sound (a := 268) (b := 2096) sub' (by decide)
  · exact good_sound (a := 524) (b := 2096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 50 _ sub' cert_7
  · exact good_sound (a := 4110) (b := 2096) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1165) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1038) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1036) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1036) (b := 2096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1229) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1164) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1292) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1548) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 5134) (b := 2096) sub' (by decide)

private def g_s6 : Graph := extend g_0 11 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 58 (extend g_s6 10 9) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 65 (extend g_s7 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 66 (extend g_s7 2 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7802) sub' (by decide)
  · exact good_sound (a := 6) (b := 3640) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 245) (b := 3592) sub' (by decide)
  · exact good_sound (a := 229) (b := 3592) sub' (by decide)
  · exact good_sound (a := 197) (b := 3640) sub' (by decide)
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 65 _ sub' cert_9
  · exact sound deg 6 66 _ sub' cert_10
  · exact good_sound (a := 4102) (b := 3640) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1165) (b := 2608) sub' (by decide)
  · exact good_sound (a := 1038) (b := 2608) sub' (by decide)
  · exact good_sound (a := 1036) (b := 2608) sub' (by decide)
  · exact good_sound (a := 1036) (b := 2608) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1229) (b := 2608) sub' (by decide)
  · exact good_sound (a := 1164) (b := 2608) sub' (by decide)
  · exact good_sound (a := 1292) (b := 2608) sub' (by decide)
  · exact sound deg 5 58 _ sub' cert_8
  · exact absurd rfl hne
  · exact node_7 deg sub'
  · exact good_sound (a := 5134) (b := 2608) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 725) (b := 3114) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 725) (b := 3112) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 221) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 853) (b := 3242) sub' (by decide)
  · exact good_sound (a := 725) (b := 3370) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 221) (b := 3104) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 725) (b := 7210) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29830

theorem PEqualNP.Outside.L_lib_29830 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29830.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
