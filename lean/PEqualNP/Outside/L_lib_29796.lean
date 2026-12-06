import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29796

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [61, 0, 0, 61, 1, 61, 27, 61, 0, 62, 63, 64, 61, 52]), (9, [2, 65, 0, 0, 66, 5, 67, 68, 69, 0, 70, 71, 8, 72]), (5, [0, 3, 73, 74, 75, 0, 0, 76, 77, 78, 79, 80, 74, 75]), (6, [0, 0, 81, 82, 82, 82, 0, 83, 84, 4, 85, 86, 82, 82]), (11, [87, 88, 88, 0, 0, 89, 90, 91, 92, 93, 94, 0, 95, 96]), (6, [0, 0, 97, 98, 98, 6, 0, 99, 100, 7, 101, 102, 98, 98]), (13, [103, 104, 104, 105, 104, 0, 0, 106, 107, 108, 104, 109, 105, 0]), (11, [87, 88, 88, 0, 0, 110, 90, 91, 92, 93, 94, 0, 111, 96]), (12, [9, 112, 10, 113, 0, 0, 114, 115, 116, 117, 118, 119, 0, 120]), (5, [0, 121, 122, 74, 123, 0, 0, 124, 125, 78, 79, 80, 74, 123]), (1, [126, 0, 0, 11, 127, 128, 129, 130, 131, 0, 132, 133, 23, 134]), (3, [135, 12, 136, 0, 0, 137, 21, 138, 139, 140, 141, 142, 0, 22]), (5, [0, 121, 13, 74, 16, 0, 0, 143, 144, 78, 79, 80, 74, 19]), (11, [14, 145, 145, 0, 0, 146, 90, 147, 15, 93, 148, 0, 149, 96]), (6, [0, 0, 150, 151, 151, 151, 0, 152, 153, 87, 154, 155, 151, 151]), (6, [0, 0, 156, 157, 157, 157, 0, 152, 156, 92, 158, 156, 157, 157]), (11, [159, 145, 145, 0, 0, 17, 90, 147, 160, 93, 148, 0, 149, 96]), (6, [0, 0, 150, 161, 161, 18, 0, 152, 162, 110, 163, 155, 161, 161]), (13, [103, 104, 104, 164, 104, 0, 0, 106, 107, 108, 104, 109, 164, 0]), (4, [165, 166, 166, 167, 0, 0, 168, 169, 170, 171, 166, 172, 20, 0]), (11, [159, 145, 145, 0, 0, 173, 90, 147, 160, 93, 148, 0, 149, 174]), (13, [175, 176, 177, 178, 176, 0, 0, 179, 180, 176, 181, 182, 176, 0]), (4, [183, 184, 185, 167, 0, 0, 186, 187, 188, 184, 189, 190, 184, 0]), (6, [0, 0, 150, 191, 191, 24, 0, 152, 156, 192, 193, 155, 26, 191]), (11, [151, 145, 145, 0, 0, 25, 90, 147, 157, 93, 148, 0, 149, 96]), (13, [103, 104, 104, 164, 104, 0, 0, 106, 107, 108, 104, 109, 164, 0]), (11, [151, 145, 145, 0, 0, 161, 90, 147, 157, 93, 148, 0, 149, 96]), (9, [28, 65, 0, 0, 66, 31, 67, 68, 69, 0, 70, 71, 32, 72]), (5, [0, 29, 73, 74, 75, 0, 0, 76, 77, 78, 79, 80, 74, 75]), (6, [0, 0, 81, 82, 82, 82, 0, 83, 84, 30, 85, 86, 82, 82]), (13, [194, 195, 195, 196, 195, 0, 0, 197, 198, 199, 195, 200, 196, 0]), (13, [201, 202, 202, 105, 202, 0, 0, 203, 204, 199, 202, 205, 105, 0])]
private def br_1 : List (Nat × List Nat) := [(13, [175, 202, 202, 178, 202, 0, 0, 203, 206, 199, 202, 205, 33, 0]), (3, [207, 34, 208, 0, 0, 209, 207, 207, 207, 140, 141, 142, 0, 51]), (1, [210, 0, 0, 35, 211, 212, 129, 130, 131, 0, 213, 214, 43, 134]), (4, [183, 215, 215, 167, 0, 0, 36, 216, 217, 218, 215, 219, 40, 0]), (5, [0, 121, 37, 220, 38, 0, 0, 143, 144, 221, 222, 223, 220, 168]), (11, [224, 145, 145, 0, 0, 146, 225, 147, 226, 93, 148, 0, 227, 228]), (11, [159, 145, 145, 0, 0, 164, 229, 147, 160, 93, 148, 0, 39, 230]), (12, [231, 149, 149, 232, 0, 0, 231, 231, 231, 233, 149, 234, 0, 235]), (11, [224, 145, 145, 0, 0, 164, 225, 147, 226, 93, 148, 0, 41, 236]), (12, [42, 149, 149, 113, 0, 0, 114, 237, 116, 117, 149, 119, 0, 238]), (5, [0, 231, 231, 74, 231, 0, 0, 239, 125, 240, 231, 241, 74, 242]), (4, [183, 215, 215, 167, 0, 0, 44, 216, 217, 218, 215, 219, 48, 0]), (5, [0, 121, 45, 220, 46, 0, 0, 143, 144, 221, 222, 223, 220, 168]), (11, [224, 145, 145, 0, 0, 146, 225, 147, 226, 93, 148, 0, 227, 228]), (11, [159, 145, 145, 0, 0, 164, 229, 147, 160, 93, 148, 0, 47, 230]), (12, [231, 243, 149, 232, 0, 0, 231, 231, 231, 233, 149, 234, 0, 235]), (11, [224, 145, 145, 0, 0, 164, 225, 147, 226, 93, 148, 0, 49, 236]), (12, [50, 243, 149, 113, 0, 0, 114, 237, 116, 117, 149, 119, 0, 238]), (5, [0, 231, 231, 74, 231, 0, 0, 239, 125, 240, 231, 241, 74, 242]), (4, [183, 244, 244, 167, 0, 0, 186, 245, 188, 246, 244, 247, 248, 0]), (9, [53, 65, 0, 0, 66, 55, 67, 68, 69, 0, 70, 71, 56, 72]), (4, [54, 244, 244, 249, 0, 0, 250, 245, 251, 246, 244, 247, 249, 0]), (6, [0, 0, 81, 252, 82, 252, 0, 83, 253, 254, 255, 256, 252, 257]), (4, [258, 244, 244, 259, 0, 0, 250, 245, 260, 246, 244, 247, 259, 0]), (4, [183, 244, 244, 167, 0, 0, 250, 245, 217, 246, 244, 247, 57, 0]), (3, [248, 58, 261, 0, 0, 248, 248, 248, 248, 262, 263, 264, 0, 248]), (11, [265, 145, 145, 0, 0, 173, 90, 147, 266, 93, 148, 0, 59, 236]), (12, [60, 149, 149, 113, 0, 0, 267, 237, 116, 117, 149, 119, 0, 120]), (5, [0, 235, 235, 74, 235, 0, 0, 268, 269, 270, 235, 271, 74, 272])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(9302, 4521), (9302, 5033), (10326, 5545), (9302, 6569), (514, 15869), (8786, 7597), (578, 15805), (642, 15741), (770, 15613), (9810, 6573), (10834, 5549), (8770, 7613), (643, 15420), (9302, 4136), (643, 12344), (771, 15548), (643, 15676), (9302, 4648), (10326, 5160), (9302, 6184), (643, 15484), (643, 12408), (771, 15612), (643, 15740), (643, 15480), (643, 14456), (3207, 12920), (2054, 13305), (3110, 13273), (3142, 12729), (3206, 13177), (3334, 12920)]
private def lf_1 : List (Nat × Nat) := [(3590, 12793), (3078, 13305), (7206, 9177), (11334, 4537), (675, 15452), (675, 12376), (803, 15580), (675, 15708), (675, 15448), (675, 14424), (9367, 4200), (9238, 4200), (610, 12312), (9366, 4200), (9494, 4200), (9750, 4200), (11286, 4200), (3239, 12888), (7335, 8792), (4610, 11773), (1142, 4104), (4674, 11709), (4738, 11645), (4866, 11517), (1142, 4616), (2166, 5128), (1142, 6152), (12866, 3517), (4642, 11741), (4739, 11324), (4739, 8248), (4867, 11452)]
private def lf_2 : List (Nat × Nat) := [(4739, 11580), (131, 7180), (114, 7180), (98, 7180), (66, 15805), (130, 15741), (258, 15613), (1138, 6156), (2162, 5132), (8258, 7613), (4722, 3469), (4722, 3084), (12882, 3501), (4722, 3468), (4722, 3340), (1142, 520), (2166, 1032), (1142, 2056), (4770, 11613), (4898, 11485), (2054, 12793), (3110, 12761), (3206, 12665), (3078, 12793), (7174, 8697), (4771, 11356), (3207, 12408), (4899, 11484), (3207, 12664), (2183, 13432), (4771, 10328), (4771, 11612)]
private def lf_3 : List (Nat × Nat) := [(3334, 12408), (2310, 13432), (3207, 12344), (3334, 12344), (3239, 12376), (3239, 12632), (2215, 13400), (3174, 12312), (1175, 12328), (1046, 12328), (4706, 24), (1110, 12328), (1174, 12328), (1302, 12328), (1558, 12328), (3094, 12328), (3174, 4120), (11302, 4120), (4706, 11677), (12818, 3533), (4706, 11292), (4706, 8216), (12946, 3405), (13074, 3277), (13842, 2509), (14866, 1485), (4706, 3485), (4626, 11757), (4706, 3100), (4690, 11693), (4754, 11629), (4882, 11501)]
private def lf_4 : List (Nat × Nat) := [(5650, 10733), (6674, 9709), (4771, 8280), (4259, 11868), (4771, 11352), (9367, 4712), (9238, 5097), (643, 12312), (9366, 4969), (9494, 4712), (9750, 4585), (11286, 5097), (610, 15773), (9238, 4585), (9366, 4457), (610, 15644), (11286, 4585), (4706, 11548), (13334, 457), (12818, 3084), (13334, 489), (131, 12312), (8274, 7597), (98, 12312), (9298, 6573), (10322, 5549), (1046, 4585), (1174, 4457), (4706, 3356), (1558, 4585), (3094, 4585), (1110, 4136)]
private def lf_5 : List (Nat × Nat) := [(1110, 4648), (2134, 5160), (1110, 6184), (3207, 12312), (3142, 12312), (3334, 12312), (7206, 8665), (11302, 4569), (3142, 12344), (11334, 4152), (1078, 4553), (1078, 4104), (1078, 4616), (1078, 6152), (1078, 12745), (11334, 4120), (7302, 8569), (1142, 12296), (1206, 4425), (1590, 4553), (3126, 4553), (9270, 4553), (4098, 11773), (1046, 12777), (1174, 12649), (1558, 12777), (3094, 12777), (5142, 8681), (643, 4120), (1110, 12713), (643, 7452), (1175, 4200)]
private def lf_6 : List (Nat × Nat) := [(1175, 12648), (1175, 4712), (2199, 5224), (1175, 6248), (1175, 12392), (610, 7581), (610, 4120), (610, 7452), (4626, 3084), (5142, 520), (6166, 1032), (5142, 2056), (3207, 4120), (3334, 4120), (7238, 8633), (1206, 12617), (7303, 8504), (1590, 12745), (3126, 12745), (7303, 8248)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 61 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 61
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

private def g_s1 : Graph := extend g_0 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 2 (extend g_s1 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 9 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 9 (extend g_s2 12 0) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s3 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 23 (extend g_s3 1 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 7180) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 11 _ sub' cert_3
  · exact good_sound (a := 114) (b := 7180) sub' (by decide)
  · exact good_sound (a := 98) (b := 7180) sub' (by decide)
  · exact good_sound (a := 66) (b := 15805) sub' (by decide)
  · exact good_sound (a := 130) (b := 15741) sub' (by decide)
  · exact good_sound (a := 258) (b := 15613) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1138) (b := 6156) sub' (by decide)
  · exact good_sound (a := 2162) (b := 5132) sub' (by decide)
  · exact sound deg 4 23 _ sub' cert_4
  · exact good_sound (a := 8258) (b := 7613) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 9 _ sub' cert_2
  · exact good_sound (a := 4610) (b := 11773) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1142) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4674) (b := 11709) sub' (by decide)
  · exact good_sound (a := 4738) (b := 11645) sub' (by decide)
  · exact good_sound (a := 4866) (b := 11517) sub' (by decide)
  · exact good_sound (a := 1142) (b := 4616) sub' (by decide)
  · exact good_sound (a := 2166) (b := 5128) sub' (by decide)
  · exact good_sound (a := 1142) (b := 6152) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12866) (b := 3517) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 2 _ sub' cert_0
  · exact good_sound (a := 514) (b := 15869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8786) (b := 7597) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 578) (b := 15805) sub' (by decide)
  · exact good_sound (a := 642) (b := 15741) sub' (by decide)
  · exact good_sound (a := 770) (b := 15613) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9810) (b := 6573) sub' (by decide)
  · exact good_sound (a := 10834) (b := 5549) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8770) (b := 7613) sub' (by decide)

private def g_s4 : Graph := extend g_0 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 28 (extend g_s4 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_s4 9 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 12

private def g_s6 : Graph := extend g_s5 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 34 (extend g_s6 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 51 (extend g_s6 3 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13334) (b := 457) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_7
  · exact good_sound (a := 12818) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13334) (b := 489) sub' (by decide)
  · exact good_sound (a := 13334) (b := 457) sub' (by decide)
  · exact good_sound (a := 13334) (b := 457) sub' (by decide)
  · exact good_sound (a := 13334) (b := 457) sub' (by decide)
  · exact good_sound (a := 1142) (b := 520) sub' (by decide)
  · exact good_sound (a := 2166) (b := 1032) sub' (by decide)
  · exact good_sound (a := 1142) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 51 _ sub' cert_8

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4706) (b := 11677) sub' (by decide)
  · exact good_sound (a := 9238) (b := 4585) sub' (by decide)
  · exact good_sound (a := 9238) (b := 4585) sub' (by decide)
  · exact good_sound (a := 4706) (b := 8216) sub' (by decide)
  · exact good_sound (a := 9238) (b := 4585) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9366) (b := 4457) sub' (by decide)
  · exact good_sound (a := 4706) (b := 11548) sub' (by decide)
  · exact good_sound (a := 9750) (b := 4585) sub' (by decide)
  · exact good_sound (a := 9238) (b := 4585) sub' (by decide)
  · exact good_sound (a := 11286) (b := 4585) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 28 _ sub' cert_5
  · exact good_sound (a := 514) (b := 15869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8786) (b := 7597) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_6
  · exact good_sound (a := 578) (b := 15805) sub' (by decide)
  · exact good_sound (a := 642) (b := 15741) sub' (by decide)
  · exact good_sound (a := 770) (b := 15613) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9810) (b := 6573) sub' (by decide)
  · exact good_sound (a := 10834) (b := 5549) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 8770) (b := 7613) sub' (by decide)

private def g_s7 : Graph := extend g_0 8 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 53 (extend g_s7 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 55 (extend g_s7 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 56 (extend g_s7 9 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 53 _ sub' cert_9
  · exact good_sound (a := 514) (b := 15869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8786) (b := 7597) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_10
  · exact good_sound (a := 578) (b := 15805) sub' (by decide)
  · exact good_sound (a := 642) (b := 15741) sub' (by decide)
  · exact good_sound (a := 770) (b := 15613) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9810) (b := 6573) sub' (by decide)
  · exact good_sound (a := 10834) (b := 5549) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_11
  · exact good_sound (a := 8770) (b := 7613) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9302) (b := 4521) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9302) (b := 4521) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 9302) (b := 4521) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 9302) (b := 4521) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9302) (b := 5033) sub' (by decide)
  · exact good_sound (a := 10326) (b := 5545) sub' (by decide)
  · exact good_sound (a := 9302) (b := 6569) sub' (by decide)
  · exact good_sound (a := 9302) (b := 4521) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29796

theorem PEqualNP.Outside.L_lib_29796 : let N : List (List ℕ) := [[7, 8], [2, 9], [10, 11], [4, 12], [5, 13], [0, 6], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4, 11], [3, 4], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29796.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
