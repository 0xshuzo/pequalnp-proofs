import Mathlib

namespace PEqualNP.Outside.L_lib_30166

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 15], [5, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [6, 13], [4, 6], [0, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 11 ∧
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
  a.testBit 6 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(14, [0, 390, 391, 392, 393, 0, 394, 395, 396, 397, 398, 325, 325, 325, 0, 326]), (3, [80, 80, 80, 0, 0, 360, 80, 94, 95, 96, 97, 0, 98, 99, 80, 360]), (1, [71, 0, 0, 0, 356, 389, 71, 211, 264, 358, 359, 79, 79, 79, 79, 357]), (2, [385, 385, 0, 0, 386, 385, 385, 230, 230, 387, 0, 230, 230, 230, 230, 388]), (7, [341, 0, 375, 376, 377, 378, 378, 0, 0, 5, 383, 341, 341, 341, 341, 384]), (9, [232, 0, 0, 379, 380, 381, 381, 344, 345, 0, 382, 345, 345, 345, 345, 347]), (0, [0, 0, 368, 369, 370, 310, 310, 0, 371, 372, 373, 339, 339, 339, 339, 374]), (9, [232, 0, 0, 363, 364, 365, 365, 232, 232, 0, 366, 232, 232, 232, 232, 367]), (4, [123, 112, 124, 84, 0, 0, 0, 125, 126, 116, 127, 118, 119, 120, 362, 128]), (4, [111, 112, 113, 84, 0, 0, 0, 114, 115, 116, 117, 118, 119, 120, 361, 122]), (3, [80, 80, 80, 0, 0, 12, 80, 94, 95, 96, 97, 0, 98, 99, 80, 11]), (4, [81, 100, 101, 84, 0, 0, 0, 102, 103, 104, 105, 106, 107, 108, 360, 110]), (4, [81, 82, 83, 84, 0, 0, 0, 85, 86, 87, 88, 89, 90, 91, 360, 93]), (1, [71, 0, 0, 0, 356, 357, 71, 211, 264, 358, 359, 79, 79, 79, 79, 357]), (1, [349, 0, 0, 0, 350, 349, 349, 351, 352, 353, 354, 354, 354, 354, 354, 355]), (7, [341, 0, 317, 318, 319, 320, 320, 0, 0, 16, 322, 341, 341, 341, 341, 348]), (9, [232, 0, 0, 342, 343, 321, 321, 344, 345, 0, 346, 345, 345, 345, 345, 347]), (0, [0, 0, 307, 308, 309, 310, 310, 0, 337, 338, 313, 339, 339, 339, 339, 340]), (9, [232, 0, 0, 333, 334, 304, 304, 232, 232, 0, 335, 232, 232, 232, 232, 336]), (2, [327, 328, 0, 0, 329, 328, 328, 330, 330, 331, 0, 330, 330, 330, 330, 332]), (14, [0, 304, 304, 305, 121, 0, 306, 22, 21, 324, 304, 325, 325, 325, 0, 326]), (7, [316, 0, 317, 318, 319, 320, 320, 0, 0, 321, 322, 316, 316, 316, 316, 323]), (0, [0, 0, 307, 308, 309, 310, 310, 0, 311, 312, 313, 314, 314, 314, 314, 315]), (4, [298, 299, 300, 84, 0, 0, 0, 174, 175, 176, 301, 118, 119, 120, 302, 303]), (1, [287, 0, 0, 0, 288, 287, 287, 289, 290, 297, 294, 294, 294, 294, 293, 294]), (1, [287, 0, 0, 0, 288, 287, 287, 289, 290, 295, 296, 296, 296, 296, 293, 296]), (1, [287, 0, 0, 0, 288, 287, 287, 289, 290, 291, 292, 292, 292, 292, 293, 294]), (15, [0, 0, 244, 285, 266, 279, 267, 233, 286, 286, 250, 286, 286, 286, 269, 0]), (2, [280, 280, 0, 0, 281, 280, 280, 228, 282, 283, 0, 282, 282, 282, 230, 284]), (15, [0, 0, 244, 278, 266, 279, 267, 223, 279, 279, 250, 279, 279, 279, 269, 0]), (5, [0, 129, 273, 131, 132, 0, 274, 275, 276, 136, 277, 138, 139, 140, 141, 0]), (7, [252, 0, 253, 254, 255, 256, 252, 0, 0, 257, 258, 32, 270, 271, 252, 272])],
    [(15, [0, 0, 259, 33, 266, 259, 267, 240, 259, 268, 259, 259, 259, 259, 269, 0]), (1, [260, 0, 0, 0, 261, 260, 260, 208, 262, 262, 263, 262, 262, 262, 264, 265]), (15, [0, 0, 244, 245, 246, 247, 247, 222, 248, 249, 250, 67, 68, 69, 251, 0]), (10, [238, 69, 239, 0, 0, 240, 69, 239, 239, 241, 0, 239, 239, 239, 242, 243]), (10, [238, 68, 239, 0, 0, 240, 68, 239, 239, 241, 0, 239, 239, 239, 242, 243]), (10, [238, 67, 239, 0, 0, 240, 67, 239, 239, 241, 0, 239, 239, 239, 242, 243]), (0, [0, 0, 213, 214, 215, 216, 216, 0, 217, 218, 219, 39, 234, 235, 236, 237]), (9, [220, 0, 0, 221, 222, 223, 224, 225, 225, 0, 40, 225, 225, 225, 232, 233]), (2, [226, 226, 0, 0, 227, 226, 226, 228, 228, 229, 0, 228, 228, 228, 230, 231]), (1, [205, 0, 0, 0, 206, 205, 205, 207, 208, 209, 210, 207, 207, 207, 211, 212]), (1, [185, 0, 0, 0, 186, 185, 185, 187, 188, 189, 190, 43, 201, 202, 203, 204]), (3, [191, 191, 143, 0, 0, 44, 191, 196, 197, 198, 153, 0, 199, 200, 191, 157]), (4, [192, 82, 83, 193, 0, 0, 0, 145, 146, 147, 88, 89, 90, 91, 194, 195]), (4, [169, 170, 47, 84, 0, 0, 0, 174, 175, 176, 46, 118, 119, 120, 183, 184]), (3, [88, 88, 88, 0, 0, 88, 88, 177, 178, 179, 153, 0, 180, 181, 182, 105]), (3, [143, 83, 143, 0, 0, 83, 143, 143, 143, 171, 153, 0, 172, 173, 143, 101]), (3, [142, 142, 143, 0, 0, 50, 142, 150, 151, 152, 153, 0, 154, 155, 142, 49]), (5, [0, 156, 157, 158, 159, 0, 160, 161, 162, 163, 164, 165, 166, 167, 168, 0]), (4, [144, 82, 83, 84, 0, 0, 0, 145, 146, 147, 88, 89, 90, 91, 148, 149]), (5, [0, 129, 130, 131, 132, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 0]), (4, [123, 112, 124, 84, 0, 0, 0, 125, 126, 116, 127, 118, 119, 120, 121, 128]), (4, [111, 112, 113, 84, 0, 0, 0, 114, 115, 116, 117, 118, 119, 120, 121, 122]), (3, [80, 80, 80, 0, 0, 56, 80, 94, 95, 96, 97, 0, 98, 99, 80, 55]), (4, [81, 100, 101, 84, 0, 0, 0, 102, 103, 104, 105, 106, 107, 108, 109, 110]), (4, [81, 82, 83, 84, 0, 0, 0, 85, 86, 87, 88, 89, 90, 91, 92, 93]), (1, [71, 0, 0, 0, 72, 73, 71, 74, 75, 76, 77, 78, 78, 78, 79, 73]), (15, [0, 0, 59, 60, 61, 62, 62, 63, 64, 65, 66, 67, 68, 69, 70, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(33908, 14347), (32888, 15367), (32880, 15367), (32864, 15367), (34292, 14347), (34164, 14347), (34420, 14347), (33904, 14347), (17479, 34864), (17479, 47152), (17479, 43056), (49248, 15367), (16451, 34872), (32882, 14733), (32866, 14733), (32888, 14467), (32888, 15107), (32888, 14851), (33890, 14733), (32888, 14339), (32888, 30723), (16463, 34864), (32874, 3477), (493, 2066), (107, 3092), (1127, 2072), (107, 3476), (107, 3348), (107, 3604), (111, 3088), (111, 2064), (111, 14352)],
  [(111, 10256), (111, 18448), (111, 34832), (16591, 34864), (16719, 34864), (16975, 34864), (17487, 34864), (20559, 34864), (24655, 34864), (33261, 2066), (32875, 3092), (32875, 3476), (32875, 3348), (32875, 3604), (32879, 3088), (32879, 2064), (32879, 14352), (32879, 10256), (32879, 18448), (1127, 34832), (36960, 2075), (1509, 2074), (36960, 2076), (36960, 2202), (36960, 2842), (1509, 2586), (36960, 3088), (1127, 2064), (1127, 14352), (1127, 10256), (1127, 18448), (1127, 47120)],
  [(41056, 2075), (41056, 2076), (41056, 2202), (41056, 2842), (41056, 3088), (1127, 43024), (122, 48517), (1140, 14347), (120, 48517), (112, 48517), (96, 14351), (1524, 14347), (1396, 14347), (634, 48517), (1136, 14347), (50247, 2096), (50247, 14384), (50247, 10288), (16480, 48517), (16459, 35892), (16845, 34866), (32878, 2961), (111, 2960), (111, 2832), (111, 2576), (32878, 19345), (107, 35860), (16587, 35892), (17227, 35892), (16971, 35892), (17869, 34866), (20555, 35892)],
  [(24651, 35892), (49613, 2098), (49227, 3124), (120, 15366), (112, 15366), (96, 14348), (49231, 2992), (49231, 2864), (49231, 2608), (1136, 14348), (49231, 2096), (49231, 14384), (49231, 10288), (16480, 15366), (33894, 2961), (1509, 2066), (17357, 34866), (20941, 34866), (25037, 34866), (1127, 2960), (1127, 2832), (1127, 2576), (239, 3088), (367, 3088), (623, 3088), (4207, 3088), (8303, 3088), (16495, 3088), (33894, 19345), (1127, 34840), (99, 14348), (115, 14348)],
  [(227, 14348), (867, 14348), (611, 14348), (1139, 14348), (16459, 3124), (108, 2961), (33895, 2072), (108, 19345), (108, 35729), (16587, 3124), (17227, 3124), (16971, 3124), (20555, 3124), (24651, 3124), (20547, 2108), (24643, 2108), (16483, 14348), (32867, 14348), (99, 14732), (115, 14732), (32888, 14466), (32888, 15234), (32888, 14978), (1139, 14732), (32888, 30851), (32867, 14732), (1141, 14474), (121, 15494), (113, 15494), (97, 14478), (1397, 14474), (1653, 14474)],
  [(1137, 14474), (32894, 15233), (1127, 15240), (17479, 35760), (16479, 48032), (17345, 34874), (127, 15232), (103, 16264), (119, 16264), (123, 14724), (123, 15236), (32890, 31109), (123, 47492), (32894, 31617), (127, 48000), (20545, 34874), (24641, 34874), (16481, 15494), (32865, 15494), (32890, 15749), (123, 15748), (16475, 48548), (123, 16260), (32890, 32133), (123, 48516), (33908, 15114), (32888, 15622), (32880, 15622), (32864, 15622), (17479, 35632), (33392, 15622), (33904, 15114)],
  [(49248, 15622), (16577, 48422), (1253, 15114), (16601, 48422), (16593, 48422), (225, 15114), (17105, 48422), (1249, 15114), (16475, 48420), (99, 14604), (115, 14604), (32888, 15106), (1123, 14604), (32888, 31491), (32867, 14604), (32880, 15114), (32864, 15114), (16475, 48932), (49248, 15114), (20673, 34874), (24769, 34874), (32993, 15114), (1140, 15114), (96, 14604), (50247, 2992), (50247, 2864), (1136, 15114), (17495, 47912), (16479, 47904), (103, 16136), (119, 16136), (123, 14596)],
  [(123, 15108), (32871, 16136), (1143, 47880), (127, 47872), (99, 15368), (115, 15368), (227, 15368), (867, 15368), (509, 15874), (509, 15362), (16483, 15368), (509, 48130), (16861, 48674), (16861, 48162), (509, 48642), (1126, 2961), (49248, 2074), (49248, 2076), (49248, 3088), (1126, 19345), (1126, 35729), (993, 31750), (1127, 30728), (16448, 2993), (1141, 30858), (121, 31878), (113, 31878), (97, 18590), (865, 31878), (609, 31878), (1137, 30858), (126, 30721)],
  [(126, 63489), (126, 30849), (1269, 31498), (249, 32006), (241, 32006), (225, 32006), (737, 32006), (1265, 31498), (126, 63617), (1525, 31242), (127, 30720), (127, 63488), (16837, 2106), (102, 32649), (118, 32649), (122, 31109), (122, 31621), (122, 63877), (1017, 31750), (1009, 31750), (2033, 30732), (33761, 31750), (1397, 30858), (1653, 30858), (32894, 30721), (32865, 31878), (32894, 30849), (761, 32006), (753, 32006), (127, 31616), (127, 31488), (1777, 30988)],
  [(127, 64256), (32993, 32006), (99, 19472), (115, 31752), (227, 31752), (867, 31752), (509, 32258), (509, 31746), (509, 64514), (32882, 31117), (32866, 31117), (32888, 31235), (33890, 31117), (32874, 19861), (36960, 18459), (41056, 18459), (33894, 31625), (1009, 30732), (993, 30732), (2017, 30732), (33761, 30732), (1125, 30858), (33894, 30729), (113, 30858), (1381, 30858), (1637, 30858), (1121, 30858), (32865, 30858), (1253, 31498), (33894, 30857), (241, 31498), (225, 31498)],
  [(1127, 31496), (753, 30988), (737, 30988), (1761, 30988), (1249, 31498), (32993, 31498), (103, 19472), (119, 31752), (32890, 31621), (32871, 31752), (32866, 18845), (1525, 30730), (123, 64516), (1143, 30728), (33895, 18448), (16448, 34874), (123, 64900), (123, 64772), (123, 65028), (127, 64512)]]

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

private def g_s1 : Graph := extend g_0 13 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 58 (extend g_s1 10 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 5

private def g_s3 : Graph := extend g_s2 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 57 (extend g_s3 15 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 15 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 54 (extend g_s4 1 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16451) (b := 34864) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32882) (b := 14733) sub' (by decide)
  · exact good_sound (a := 32866) (b := 14733) sub' (by decide)
  · exact good_sound (a := 16451) (b := 34864) sub' (by decide)
  · exact good_sound (a := 16579) (b := 34864) sub' (by decide)
  · exact good_sound (a := 17219) (b := 34864) sub' (by decide)
  · exact good_sound (a := 33378) (b := 14733) sub' (by decide)
  · exact good_sound (a := 33890) (b := 14733) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_2
  · exact good_sound (a := 20547) (b := 34864) sub' (by decide)
  · exact good_sound (a := 24643) (b := 34864) sub' (by decide)
  · exact good_sound (a := 49250) (b := 14733) sub' (by decide)
  · exact good_sound (a := 32866) (b := 14733) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 53 (extend g_s3 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 52 (extend g_s3 15 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33892) (b := 14347) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_1
  · exact good_sound (a := 32880) (b := 14347) sub' (by decide)
  · exact good_sound (a := 32864) (b := 14347) sub' (by decide)
  · exact good_sound (a := 32864) (b := 14347) sub' (by decide)
  · exact good_sound (a := 34276) (b := 14347) sub' (by decide)
  · exact good_sound (a := 34148) (b := 14347) sub' (by decide)
  · exact good_sound (a := 34404) (b := 14347) sub' (by decide)
  · exact good_sound (a := 33888) (b := 14347) sub' (by decide)
  · exact node_4 deg sub'
  · exact sound deg 2 53 _ sub' cert_3
  · exact sound deg 2 52 _ sub' cert_4
  · exact good_sound (a := 49248) (b := 14347) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16474) (b := 15781) sub' (by decide)
  · exact good_sound (a := 17492) (b := 14347) sub' (by decide)
  · exact good_sound (a := 16472) (b := 15781) sub' (by decide)
  · exact good_sound (a := 16464) (b := 15781) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16448) (b := 15781) sub' (by decide)
  · exact good_sound (a := 17876) (b := 14347) sub' (by decide)
  · exact good_sound (a := 17748) (b := 14347) sub' (by decide)
  · exact good_sound (a := 16986) (b := 15781) sub' (by decide)
  · exact good_sound (a := 17488) (b := 14347) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 20544) (b := 34874) sub' (by decide)
  · exact good_sound (a := 24640) (b := 34874) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49242) (b := 15781) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 51 (extend g_s1 10 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_0
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact good_sound (a := 32890) (b := 16261) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_5

private def g_s5 : Graph := extend g_0 13 2

private def g_s6 : Graph := extend g_s5 10 1

private def g_s7 : Graph := extend g_s6 9 11

private def g_s8 : Graph := extend g_s7 15 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 48 (extend g_s8 1 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 115) (b := 14348) sub' (by decide)
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact good_sound (a := 227) (b := 14348) sub' (by decide)
  · exact good_sound (a := 867) (b := 14348) sub' (by decide)
  · exact good_sound (a := 611) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1123) (b := 14348) sub' (by decide)
  · exact sound deg 3 48 _ sub' cert_6
  · exact good_sound (a := 20547) (b := 34876) sub' (by decide)
  · exact good_sound (a := 24643) (b := 34876) sub' (by decide)
  · exact good_sound (a := 16483) (b := 14348) sub' (by decide)
  · exact good_sound (a := 32867) (b := 14348) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 32888) (b := 15366) sub' (by decide)
  · exact good_sound (a := 32880) (b := 15366) sub' (by decide)
  · exact good_sound (a := 32864) (b := 15366) sub' (by decide)
  · exact good_sound (a := 32864) (b := 15366) sub' (by decide)
  · exact good_sound (a := 17479) (b := 35760) sub' (by decide)
  · exact good_sound (a := 17479) (b := 35632) sub' (by decide)
  · exact good_sound (a := 17479) (b := 35376) sub' (by decide)
  · exact good_sound (a := 33904) (b := 14348) sub' (by decide)
  · exact good_sound (a := 17479) (b := 34864) sub' (by decide)
  · exact good_sound (a := 17479) (b := 47152) sub' (by decide)
  · exact good_sound (a := 17479) (b := 43056) sub' (by decide)
  · exact good_sound (a := 49248) (b := 15366) sub' (by decide)
  · exact absurd rfl hne

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 993) (b := 15366) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1017) (b := 15366) sub' (by decide)
  · exact good_sound (a := 1009) (b := 15366) sub' (by decide)
  · exact good_sound (a := 993) (b := 15366) sub' (by decide)
  · exact good_sound (a := 993) (b := 15366) sub' (by decide)
  · exact good_sound (a := 993) (b := 15366) sub' (by decide)
  · exact good_sound (a := 993) (b := 15366) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2033) (b := 14348) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 21441) (b := 34874) sub' (by decide)
  · exact good_sound (a := 25537) (b := 34874) sub' (by decide)
  · exact good_sound (a := 17377) (b := 15366) sub' (by decide)
  · exact good_sound (a := 33761) (b := 15366) sub' (by decide)

private def g_s9 : Graph := extend g_s5 10 5

private def g_s10 : Graph := extend g_s9 9 11

private def g_s11 : Graph := extend g_s10 15 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 45 (extend g_s11 1 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 115) (b := 14348) sub' (by decide)
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact good_sound (a := 99) (b := 14348) sub' (by decide)
  · exact good_sound (a := 227) (b := 14348) sub' (by decide)
  · exact good_sound (a := 867) (b := 14348) sub' (by decide)
  · exact good_sound (a := 611) (b := 14348) sub' (by decide)
  · exact good_sound (a := 1123) (b := 14348) sub' (by decide)
  · exact sound deg 3 45 _ sub' cert_7
  · exact good_sound (a := 20547) (b := 34872) sub' (by decide)
  · exact good_sound (a := 24643) (b := 34872) sub' (by decide)
  · exact good_sound (a := 16483) (b := 14348) sub' (by decide)
  · exact good_sound (a := 32867) (b := 14348) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 32880) (b := 14348) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact good_sound (a := 32864) (b := 14348) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48548) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48420) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48676) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact good_sound (a := 16475) (b := 48164) sub' (by decide)
  · exact good_sound (a := 49248) (b := 14348) sub' (by decide)
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17345) (b := 48166) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17369) (b := 48166) sub' (by decide)
  · exact good_sound (a := 17361) (b := 48166) sub' (by decide)
  · exact good_sound (a := 993) (b := 14348) sub' (by decide)
  · exact good_sound (a := 17345) (b := 48166) sub' (by decide)
  · exact good_sound (a := 17345) (b := 48166) sub' (by decide)
  · exact good_sound (a := 17345) (b := 48166) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2017) (b := 14348) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 21441) (b := 34874) sub' (by decide)
  · exact good_sound (a := 25537) (b := 34874) sub' (by decide)
  · exact good_sound (a := 17345) (b := 48166) sub' (by decide)
  · exact good_sound (a := 33761) (b := 14348) sub' (by decide)

private def g_s12 : Graph := extend g_s5 10 15

private def g_s13 : Graph := extend g_s12 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 42 (extend g_s13 5 2) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 122) (b := 48517) sub' (by decide)
  · exact sound deg 4 42 _ sub' cert_8
  · exact good_sound (a := 120) (b := 48517) sub' (by decide)
  · exact good_sound (a := 112) (b := 48517) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 96) (b := 14348) sub' (by decide)
  · exact good_sound (a := 50247) (b := 2992) sub' (by decide)
  · exact good_sound (a := 50247) (b := 2864) sub' (by decide)
  · exact good_sound (a := 634) (b := 48517) sub' (by decide)
  · exact good_sound (a := 1136) (b := 14348) sub' (by decide)
  · exact good_sound (a := 50247) (b := 2096) sub' (by decide)
  · exact good_sound (a := 50247) (b := 14384) sub' (by decide)
  · exact good_sound (a := 50247) (b := 10288) sub' (by decide)
  · exact good_sound (a := 16480) (b := 48517) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 993) (b := 48134) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1017) (b := 48134) sub' (by decide)
  · exact good_sound (a := 1009) (b := 48134) sub' (by decide)
  · exact good_sound (a := 993) (b := 48134) sub' (by decide)
  · exact good_sound (a := 993) (b := 48134) sub' (by decide)
  · exact good_sound (a := 993) (b := 48134) sub' (by decide)
  · exact good_sound (a := 993) (b := 48134) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2033) (b := 14348) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 21441) (b := 34874) sub' (by decide)
  · exact good_sound (a := 25537) (b := 34874) sub' (by decide)
  · exact good_sound (a := 17377) (b := 48134) sub' (by decide)
  · exact good_sound (a := 33761) (b := 14348) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 123) (b := 15364) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 123) (b := 15876) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 123) (b := 15364) sub' (by decide)
  · exact good_sound (a := 123) (b := 15364) sub' (by decide)
  · exact good_sound (a := 123) (b := 15364) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact node_12 deg sub'

private def g_s14 : Graph := extend g_0 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 41 (extend g_s14 15 3) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 15 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 38 (extend g_s15 10 1) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact sound deg 4 38 _ sub' cert_10
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16475) (b := 48548) sub' (by decide)
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 16260) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 123) (b := 48516) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 37 (extend g_s14 15 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 36 (extend g_s14 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 35 (extend g_s14 15 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33908) (b := 14474) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_9
  · exact good_sound (a := 32880) (b := 14474) sub' (by decide)
  · exact good_sound (a := 32864) (b := 14474) sub' (by decide)
  · exact good_sound (a := 32864) (b := 14474) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 34164) (b := 14474) sub' (by decide)
  · exact good_sound (a := 34420) (b := 14474) sub' (by decide)
  · exact good_sound (a := 33904) (b := 14474) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_11
  · exact sound deg 2 36 _ sub' cert_12
  · exact sound deg 2 35 _ sub' cert_13
  · exact good_sound (a := 49248) (b := 14474) sub' (by decide)
  · exact absurd rfl hne

private def g_s16 : Graph := extend g_0 13 8

private def g_s17 : Graph := extend g_s16 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 34 (extend g_s17 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 31 (extend g_s17 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 30 (extend g_s17 10 15) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_14
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 31 _ sub' cert_15
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 123) (b := 16132) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 29 (extend g_s16 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 28 (extend g_s16 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 27 (extend g_s16 9 15) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32894) (b := 15233) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1143) (b := 15112) sub' (by decide)
  · exact node_17 deg sub'
  · exact sound deg 2 29 _ sub' cert_17
  · exact good_sound (a := 17345) (b := 34878) sub' (by decide)
  · exact good_sound (a := 127) (b := 15232) sub' (by decide)
  · exact good_sound (a := 127) (b := 15104) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 28 _ sub' cert_18
  · exact good_sound (a := 127) (b := 15104) sub' (by decide)
  · exact good_sound (a := 127) (b := 15104) sub' (by decide)
  · exact good_sound (a := 127) (b := 15104) sub' (by decide)
  · exact good_sound (a := 32894) (b := 31617) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_19

private def g_s18 : Graph := extend g_0 13 10

private def g_s19 : Graph := extend g_s18 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 26 (extend g_s19 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 25 (extend g_s19 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 24 (extend g_s19 10 15) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 15749) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_20
  · exact good_sound (a := 123) (b := 15364) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 25 _ sub' cert_21
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 123) (b := 15748) sub' (by decide)
  · exact good_sound (a := 123) (b := 15620) sub' (by decide)
  · exact good_sound (a := 123) (b := 15876) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 127) (b := 15360) sub' (by decide)
  · exact good_sound (a := 127) (b := 15360) sub' (by decide)
  · exact good_sound (a := 127) (b := 15360) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_22

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 103) (b := 15368) sub' (by decide)
  · exact good_sound (a := 103) (b := 15368) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 119) (b := 15368) sub' (by decide)
  · exact good_sound (a := 103) (b := 15368) sub' (by decide)
  · exact good_sound (a := 103) (b := 15368) sub' (by decide)
  · exact good_sound (a := 231) (b := 15368) sub' (by decide)
  · exact good_sound (a := 359) (b := 15368) sub' (by decide)
  · exact good_sound (a := 615) (b := 15368) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 20933) (b := 34874) sub' (by decide)
  · exact good_sound (a := 25029) (b := 34874) sub' (by decide)
  · exact good_sound (a := 16487) (b := 15368) sub' (by decide)
  · exact good_sound (a := 32871) (b := 15368) sub' (by decide)

private def g_s20 : Graph := extend g_0 13 14

private def g_s21 : Graph := extend g_s20 10 1

private def g_s22 : Graph := extend g_s21 15 14

private def g_s23 : Graph := extend g_s22 5 1

private def g_s24 : Graph := extend g_s23 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 23 (extend g_s24 9 4) = true := by
  decide +kernel

private def g_s25 : Graph := extend g_s24 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 20 (extend g_s25 4 14) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49248) (b := 2075) sub' (by decide)
  · exact good_sound (a := 993) (b := 2074) sub' (by decide)
  · exact good_sound (a := 993) (b := 2076) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49248) (b := 2202) sub' (by decide)
  · exact good_sound (a := 49248) (b := 2842) sub' (by decide)
  · exact good_sound (a := 49248) (b := 2586) sub' (by decide)
  · exact good_sound (a := 993) (b := 3088) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2064) sub' (by decide)
  · exact good_sound (a := 1127) (b := 14352) sub' (by decide)
  · exact good_sound (a := 1127) (b := 10256) sub' (by decide)
  · exact sound deg 3 20 _ sub' cert_24
  · exact good_sound (a := 993) (b := 34842) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 19 (extend g_s24 9 10) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1126) (b := 31625) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_23
  · exact node_25 deg sub'
  · exact good_sound (a := 17345) (b := 2106) sub' (by decide)
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 19 _ sub' cert_25
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact good_sound (a := 126) (b := 31617) sub' (by decide)
  · exact good_sound (a := 126) (b := 64385) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 63520) sub' (by decide)
  · exact good_sound (a := 94) (b := 63520) sub' (by decide)
  · exact good_sound (a := 92) (b := 63520) sub' (by decide)
  · exact good_sound (a := 88) (b := 31751) sub' (by decide)
  · exact good_sound (a := 80) (b := 30735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 222) (b := 63520) sub' (by decide)
  · exact good_sound (a := 348) (b := 63520) sub' (by decide)
  · exact good_sound (a := 606) (b := 63520) sub' (by decide)
  · exact good_sound (a := 1094) (b := 63520) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 4160) (b := 51248) sub' (by decide)
  · exact good_sound (a := 8256) (b := 51248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 34261) (b := 30762) sub' (by decide)

private def g_s26 : Graph := extend g_s22 5 14

private def g_s27 : Graph := extend g_s26 4 14

private def g_s28 : Graph := extend g_s27 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 18 (extend g_s28 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 17 (extend g_s28 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 15 (extend g_s28 14 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 14 (extend g_s28 14 10) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1525) (b := 30730) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_26
  · exact good_sound (a := 1127) (b := 30728) sub' (by decide)
  · exact good_sound (a := 1127) (b := 18448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16448) (b := 2107) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_27
  · exact sound deg 3 15 _ sub' cert_28
  · exact good_sound (a := 1525) (b := 31242) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_29
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 127) (b := 63488) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 30752) sub' (by decide)
  · exact good_sound (a := 94) (b := 30752) sub' (by decide)
  · exact good_sound (a := 92) (b := 30752) sub' (by decide)
  · exact good_sound (a := 88) (b := 31751) sub' (by decide)
  · exact good_sound (a := 80) (b := 30735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 222) (b := 30752) sub' (by decide)
  · exact good_sound (a := 348) (b := 30752) sub' (by decide)
  · exact good_sound (a := 606) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1094) (b := 30752) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 4160) (b := 18480) sub' (by decide)
  · exact good_sound (a := 8256) (b := 18480) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 32863) (b := 30752) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16480) (b := 2075) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2074) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2076) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16480) (b := 2202) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2842) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2586) sub' (by decide)
  · exact good_sound (a := 16480) (b := 3088) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2064) sub' (by decide)
  · exact good_sound (a := 1127) (b := 14352) sub' (by decide)
  · exact good_sound (a := 1127) (b := 10256) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 16480) (b := 34843) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_23 deg sub'
  · exact good_sound (a := 1140) (b := 30731) sub' (by decide)
  · exact good_sound (a := 120) (b := 31751) sub' (by decide)
  · exact good_sound (a := 112) (b := 31751) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 96) (b := 30735) sub' (by decide)
  · exact good_sound (a := 1524) (b := 30731) sub' (by decide)
  · exact good_sound (a := 1396) (b := 30731) sub' (by decide)
  · exact good_sound (a := 1652) (b := 30731) sub' (by decide)
  · exact good_sound (a := 1136) (b := 30731) sub' (by decide)
  · exact good_sound (a := 17479) (b := 2096) sub' (by decide)
  · exact good_sound (a := 17479) (b := 14384) sub' (by decide)
  · exact good_sound (a := 17479) (b := 10288) sub' (by decide)
  · exact node_26 deg sub'
  · exact absurd (by decide) hn

private theorem node_21 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33908) (b := 30731) sub' (by decide)
  · exact good_sound (a := 32888) (b := 31751) sub' (by decide)
  · exact good_sound (a := 32880) (b := 31751) sub' (by decide)
  · exact good_sound (a := 32864) (b := 31751) sub' (by decide)
  · exact good_sound (a := 32864) (b := 31751) sub' (by decide)
  · exact good_sound (a := 34292) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34164) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34420) (b := 30731) sub' (by decide)
  · exact good_sound (a := 33904) (b := 30731) sub' (by decide)
  · exact good_sound (a := 17479) (b := 34864) sub' (by decide)
  · exact good_sound (a := 17479) (b := 47152) sub' (by decide)
  · exact good_sound (a := 17479) (b := 43056) sub' (by decide)
  · exact node_22 deg sub'
  · exact absurd rfl hne

private def g_s29 : Graph := extend g_s20 10 5

private def g_s30 : Graph := extend g_s29 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 13 (extend g_s30 15 3) = true := by
  decide +kernel

private def g_s31 : Graph := extend g_s30 15 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 10 (extend g_s31 1 11) = true := by
  decide +kernel

private theorem node_31 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16451) (b := 34864) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32882) (b := 31117) sub' (by decide)
  · exact good_sound (a := 32866) (b := 31117) sub' (by decide)
  · exact good_sound (a := 16451) (b := 34864) sub' (by decide)
  · exact good_sound (a := 16579) (b := 34864) sub' (by decide)
  · exact good_sound (a := 17219) (b := 34864) sub' (by decide)
  · exact good_sound (a := 33378) (b := 31117) sub' (by decide)
  · exact good_sound (a := 33890) (b := 31117) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_31
  · exact good_sound (a := 20547) (b := 34864) sub' (by decide)
  · exact good_sound (a := 24643) (b := 34864) sub' (by decide)
  · exact good_sound (a := 16451) (b := 34864) sub' (by decide)
  · exact good_sound (a := 32866) (b := 31117) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 9 (extend g_s30 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 8 (extend g_s30 15 13) = true := by
  decide +kernel

private def g_s32 : Graph := extend g_s30 15 14

private def g_s33 : Graph := extend g_s32 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 7 (extend g_s33 14 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 6 (extend g_s33 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 3 4 (extend g_s33 14 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 3 (extend g_s33 14 10) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1509) (b := 30730) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_34
  · exact good_sound (a := 1127) (b := 30728) sub' (by decide)
  · exact good_sound (a := 1127) (b := 18448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16448) (b := 34874) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_35
  · exact sound deg 3 4 _ sub' cert_36
  · exact good_sound (a := 1509) (b := 31242) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_37
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact good_sound (a := 127) (b := 30720) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 127) (b := 63488) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 49248) (b := 2075) sub' (by decide)
  · exact good_sound (a := 1509) (b := 2074) sub' (by decide)
  · exact good_sound (a := 49248) (b := 2076) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 49248) (b := 2202) sub' (by decide)
  · exact good_sound (a := 49248) (b := 2842) sub' (by decide)
  · exact good_sound (a := 1509) (b := 2586) sub' (by decide)
  · exact good_sound (a := 49248) (b := 3088) sub' (by decide)
  · exact good_sound (a := 1127) (b := 2064) sub' (by decide)
  · exact good_sound (a := 1127) (b := 14352) sub' (by decide)
  · exact good_sound (a := 1127) (b := 10256) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 1509) (b := 34842) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33892) (b := 30731) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_30
  · exact good_sound (a := 32880) (b := 30731) sub' (by decide)
  · exact good_sound (a := 32864) (b := 30731) sub' (by decide)
  · exact good_sound (a := 32864) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34276) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34148) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34404) (b := 30731) sub' (by decide)
  · exact good_sound (a := 33888) (b := 30731) sub' (by decide)
  · exact node_31 deg sub'
  · exact sound deg 2 9 _ sub' cert_32
  · exact sound deg 2 8 _ sub' cert_33
  · exact node_32 deg sub'
  · exact absurd rfl hne

private theorem node_29 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1493) (b := 63530) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 1108) (b := 30731) sub' (by decide)
  · exact good_sound (a := 88) (b := 31783) sub' (by decide)
  · exact good_sound (a := 80) (b := 30735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 1492) (b := 63530) sub' (by decide)
  · exact good_sound (a := 1364) (b := 63530) sub' (by decide)
  · exact good_sound (a := 602) (b := 32165) sub' (by decide)
  · exact good_sound (a := 1104) (b := 63530) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 4160) (b := 34874) sub' (by decide)
  · exact good_sound (a := 8256) (b := 34874) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 32858) (b := 32165) sub' (by decide)

private def g_s34 : Graph := extend g_s20 10 15

private def g_s35 : Graph := extend g_s34 5 14

private def g_s36 : Graph := extend g_s35 4 14

private def g_s37 : Graph := extend g_s36 6 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 2 (extend g_s37 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 1 (extend g_s37 15 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 0 (extend g_s37 15 14) = true := by
  decide +kernel

private theorem node_37 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33892) (b := 30731) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_38
  · exact good_sound (a := 32880) (b := 30731) sub' (by decide)
  · exact good_sound (a := 32864) (b := 30731) sub' (by decide)
  · exact good_sound (a := 32864) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34276) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34148) (b := 30731) sub' (by decide)
  · exact good_sound (a := 34404) (b := 30731) sub' (by decide)
  · exact good_sound (a := 33888) (b := 30731) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_39
  · exact good_sound (a := 36960) (b := 18459) sub' (by decide)
  · exact good_sound (a := 41056) (b := 18459) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_40
  · exact absurd rfl hne

private theorem node_36 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 30752) sub' (by decide)
  · exact good_sound (a := 94) (b := 30752) sub' (by decide)
  · exact good_sound (a := 92) (b := 30752) sub' (by decide)
  · exact good_sound (a := 88) (b := 64519) sub' (by decide)
  · exact good_sound (a := 80) (b := 30735) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 222) (b := 30752) sub' (by decide)
  · exact good_sound (a := 348) (b := 30752) sub' (by decide)
  · exact good_sound (a := 606) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1112) (b := 30752) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 4160) (b := 18480) sub' (by decide)
  · exact good_sound (a := 8256) (b := 18480) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 32863) (b := 30752) sub' (by decide)

private theorem node_35 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16480) (b := 2075) sub' (by decide)
  · exact good_sound (a := 34277) (b := 2074) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2076) sub' (by decide)
  · exact good_sound (a := 33895) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16480) (b := 2202) sub' (by decide)
  · exact good_sound (a := 16480) (b := 2842) sub' (by decide)
  · exact good_sound (a := 34277) (b := 2586) sub' (by decide)
  · exact good_sound (a := 16480) (b := 3088) sub' (by decide)
  · exact good_sound (a := 33895) (b := 2064) sub' (by decide)
  · exact good_sound (a := 33895) (b := 14352) sub' (by decide)
  · exact good_sound (a := 33895) (b := 10256) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 16480) (b := 34842) sub' (by decide)

private theorem node_34 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 122) (b := 64901) sub' (by decide)
  · exact good_sound (a := 1140) (b := 30731) sub' (by decide)
  · exact good_sound (a := 120) (b := 64901) sub' (by decide)
  · exact good_sound (a := 112) (b := 64901) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 96) (b := 30735) sub' (by decide)
  · exact good_sound (a := 1524) (b := 30731) sub' (by decide)
  · exact good_sound (a := 1396) (b := 30731) sub' (by decide)
  · exact good_sound (a := 634) (b := 64901) sub' (by decide)
  · exact good_sound (a := 1136) (b := 30731) sub' (by decide)
  · exact good_sound (a := 50247) (b := 2096) sub' (by decide)
  · exact good_sound (a := 50247) (b := 14384) sub' (by decide)
  · exact good_sound (a := 50247) (b := 10288) sub' (by decide)
  · exact node_35 deg sub'
  · exact absurd (by decide) hn

private theorem node_20 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_29 deg sub'
  · exact good_sound (a := 17861) (b := 34874) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32645) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact good_sound (a := 32890) (b := 32133) sub' (by decide)
  · exact node_34 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 1525) (b := 14346) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1143) (b := 14344) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17877) (b := 47146) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact node_16 deg sub'
  · exact good_sound (a := 1525) (b := 14858) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 127) (b := 14336) sub' (by decide)
  · exact good_sound (a := 127) (b := 14336) sub' (by decide)
  · exact absurd rfl hne
  · exact node_20 deg sub'
  · exact good_sound (a := 1525) (b := 47114) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30166

theorem PEqualNP.Outside.L_lib_30166 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [0, 15], [5, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [6, 13], [4, 6], [0, 5], [0, 1]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30166.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
