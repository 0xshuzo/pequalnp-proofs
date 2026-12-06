import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30326

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [3, 5], [1, 13], [4, 9], [1, 2], [3, 6], [4, 7], [3, 8], [0, 4], [4, 10], [1, 11], [4, 12], [1, 4], [3, 14], [1, 15], [1, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 64, 1, 0, 0, 65, 66, 67, 68, 69, 70, 71, 72, 58, 73, 74]), (12, [75, 0, 76, 75, 0, 2, 26, 77, 78, 75, 75, 75, 0, 79, 80, 81]), (11, [82, 3, 83, 82, 0, 12, 19, 84, 85, 82, 82, 0, 0, 86, 87, 88]), (15, [4, 0, 89, 0, 90, 91, 92, 93, 94, 9, 10, 95, 96, 89, 89, 0]), (4, [97, 0, 0, 5, 0, 98, 99, 100, 101, 6, 7, 102, 103, 104, 105, 106]), (1, [107, 0, 108, 0, 109, 0, 110, 111, 112, 113, 114, 115, 116, 108, 108, 108]), (3, [117, 118, 118, 0, 0, 118, 118, 119, 120, 0, 121, 122, 123, 124, 125, 126]), (9, [127, 128, 129, 127, 0, 128, 128, 130, 131, 0, 0, 8, 132, 133, 134, 135]), (10, [136, 0, 137, 136, 138, 139, 140, 141, 142, 136, 0, 0, 143, 144, 145, 146]), (3, [117, 147, 148, 0, 0, 149, 150, 119, 120, 0, 151, 152, 153, 154, 155, 156]), (9, [127, 157, 129, 127, 0, 158, 159, 130, 131, 0, 0, 11, 160, 161, 162, 163]), (10, [136, 0, 164, 136, 165, 166, 167, 141, 142, 168, 0, 0, 169, 164, 164, 164]), (1, [107, 0, 170, 0, 171, 0, 172, 173, 174, 13, 15, 17, 175, 170, 170, 170]), (3, [117, 14, 176, 0, 0, 177, 178, 119, 120, 0, 179, 180, 181, 124, 125, 126]), (4, [97, 0, 0, 113, 0, 182, 183, 184, 185, 118, 186, 187, 188, 189, 190, 191]), (4, [97, 0, 0, 114, 0, 192, 193, 194, 195, 196, 16, 197, 198, 199, 200, 201]), (9, [127, 128, 202, 127, 0, 203, 204, 130, 131, 0, 0, 205, 206, 133, 134, 135]), (4, [97, 0, 0, 115, 0, 207, 208, 209, 210, 211, 18, 102, 103, 212, 213, 214]), (10, [215, 0, 216, 215, 215, 217, 218, 219, 220, 221, 0, 0, 222, 223, 224, 225]), (1, [107, 0, 226, 0, 227, 0, 110, 111, 228, 20, 22, 24, 229, 226, 226, 226]), (3, [117, 21, 176, 0, 0, 230, 178, 119, 120, 0, 231, 232, 233, 124, 125, 126]), (4, [97, 0, 0, 113, 0, 182, 183, 184, 185, 118, 186, 187, 188, 189, 190, 191]), (4, [97, 0, 0, 114, 0, 192, 193, 194, 195, 196, 23, 197, 198, 199, 200, 201]), (9, [127, 128, 202, 127, 0, 234, 204, 130, 131, 0, 0, 235, 236, 133, 134, 135]), (4, [97, 0, 0, 115, 0, 207, 208, 209, 210, 211, 25, 102, 103, 212, 213, 214]), (10, [215, 0, 216, 215, 215, 217, 218, 219, 220, 221, 0, 0, 237, 223, 224, 225]), (11, [82, 27, 83, 82, 0, 39, 46, 84, 85, 82, 82, 0, 0, 86, 87, 88]), (15, [28, 0, 89, 0, 90, 91, 92, 93, 94, 36, 37, 238, 239, 89, 89, 0]), (4, [97, 0, 0, 29, 0, 98, 99, 100, 101, 33, 34, 102, 103, 104, 105, 106]), (5, [240, 241, 241, 0, 242, 0, 0, 30, 243, 244, 245, 246, 247, 241, 241, 241]), (6, [248, 249, 249, 248, 0, 249, 0, 0, 31, 250, 251, 252, 253, 249, 249, 249]), (7, [32, 254, 254, 0, 255, 254, 254, 0, 0, 256, 257, 258, 259, 254, 254, 254])]
private def br_1 : List (Nat × List Nat) := [(8, [0, 260, 260, 261, 0, 260, 260, 260, 0, 262, 263, 264, 265, 260, 260, 260]), (3, [117, 118, 118, 0, 0, 118, 118, 119, 120, 0, 121, 122, 123, 124, 125, 126]), (9, [127, 128, 129, 127, 0, 128, 128, 130, 131, 0, 0, 35, 132, 133, 134, 135]), (10, [136, 0, 137, 136, 138, 139, 140, 141, 142, 136, 0, 0, 143, 144, 145, 146]), (3, [117, 266, 148, 0, 0, 267, 150, 119, 120, 0, 151, 152, 153, 154, 155, 156]), (9, [127, 268, 129, 127, 0, 269, 159, 130, 131, 0, 0, 38, 160, 161, 162, 163]), (10, [136, 0, 164, 136, 165, 166, 167, 141, 142, 168, 0, 0, 270, 164, 164, 164]), (1, [107, 0, 170, 0, 171, 0, 172, 173, 174, 40, 42, 44, 271, 170, 170, 170]), (3, [117, 41, 176, 0, 0, 230, 178, 119, 120, 0, 179, 180, 272, 124, 125, 126]), (4, [97, 0, 0, 113, 0, 182, 183, 184, 185, 118, 186, 187, 188, 189, 190, 191]), (4, [97, 0, 0, 114, 0, 192, 193, 194, 195, 196, 43, 197, 198, 199, 200, 201]), (9, [127, 128, 202, 127, 0, 234, 204, 130, 131, 0, 0, 205, 273, 133, 134, 135]), (4, [97, 0, 0, 115, 0, 207, 208, 209, 210, 211, 45, 102, 103, 212, 213, 214]), (10, [215, 0, 216, 215, 215, 217, 218, 219, 220, 221, 0, 0, 274, 223, 224, 225]), (15, [47, 0, 89, 0, 90, 91, 92, 93, 94, 55, 56, 238, 239, 89, 89, 0]), (4, [97, 0, 0, 48, 0, 98, 99, 100, 101, 52, 53, 102, 103, 104, 105, 106]), (5, [240, 241, 241, 0, 275, 0, 0, 49, 276, 244, 245, 246, 247, 241, 241, 241]), (6, [277, 249, 249, 277, 0, 249, 0, 0, 50, 250, 251, 252, 253, 249, 249, 249]), (7, [51, 254, 254, 0, 278, 254, 254, 0, 0, 256, 257, 258, 259, 254, 254, 254]), (8, [0, 260, 260, 261, 0, 260, 260, 260, 0, 262, 263, 264, 265, 260, 260, 260]), (3, [117, 118, 118, 0, 0, 118, 118, 119, 120, 0, 121, 122, 123, 124, 125, 126]), (9, [127, 128, 129, 127, 0, 128, 128, 130, 131, 0, 0, 54, 132, 133, 134, 135]), (10, [136, 0, 137, 136, 138, 139, 140, 141, 142, 136, 0, 0, 143, 144, 145, 146]), (3, [117, 266, 148, 0, 0, 267, 150, 119, 120, 0, 151, 279, 280, 154, 155, 156]), (9, [127, 268, 129, 127, 0, 269, 159, 130, 131, 0, 0, 57, 281, 161, 162, 163]), (10, [136, 0, 164, 136, 282, 283, 284, 141, 142, 168, 0, 0, 285, 164, 164, 164]), (2, [59, 0, 0, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 0, 62, 296]), (12, [75, 0, 76, 75, 0, 60, 61, 77, 78, 75, 75, 75, 0, 79, 80, 81]), (15, [297, 0, 89, 0, 90, 91, 92, 93, 94, 298, 299, 95, 96, 89, 89, 0]), (15, [297, 0, 89, 0, 90, 91, 92, 93, 94, 300, 301, 238, 239, 89, 89, 0]), (13, [302, 303, 304, 0, 305, 306, 307, 308, 309, 310, 311, 312, 313, 0, 0, 63]), (14, [314, 0, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 315, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(483, 65052), (481, 65054), (449, 65086), (385, 65150), (257, 65278), (2019, 57372), (1507, 57884), (6627, 57884), (4579, 60956), (16867, 15900), (33251, 15900), (7689, 57846), (115, 65036), (7817, 57462), (7945, 57462), (15881, 502), (56841, 502), (40457, 25078), (3593, 57846), (115, 60940), (3721, 57462), (3849, 57462), (11785, 502), (52745, 502), (36361, 25078), (27, 57348), (1547, 57364), (1547, 57844), (1547, 57812), (1547, 57748), (1547, 57620), (1547, 63988)]
private def lf_1 : List (Nat × Nat) := [(1547, 61940), (17, 65262), (113, 65038), (81, 65070), (401, 65070), (273, 65262), (2065, 59118), (4113, 61166), (57361, 7918), (49169, 16110), (32785, 32494), (19, 65260), (25, 57350), (7721, 57366), (7721, 57814), (7721, 57750), (7721, 57622), (25, 65030), (25, 64518), (25, 63494), (25, 61446), (9, 65526), (529, 57582), (137, 65142), (265, 65142), (529, 64750), (529, 63726), (529, 61678), (8201, 8182), (49161, 8182), (32777, 32758), (521, 65014)]
private def lf_2 : List (Nat × Nat) := [(3089, 58094), (115, 57868), (649, 64630), (777, 64630), (3089, 62190), (8713, 7670), (49673, 7670), (33289, 32246), (1545, 57846), (115, 58892), (1041, 64238), (1137, 64014), (1105, 64046), (1673, 57462), (1801, 57462), (5137, 60142), (9737, 502), (50697, 502), (34313, 25078), (11, 65524), (115, 57356), (41, 65044), (201, 65044), (1035, 57876), (2059, 57876), (4107, 60948), (8201, 502), (49161, 502), (32777, 25078), (523, 65012), (553, 64532), (713, 64532)]
private def lf_3 : List (Nat × Nat) := [(4619, 60436), (8713, 502), (49673, 502), (33289, 25078), (27, 58372), (2571, 58388), (2571, 58868), (2571, 58836), (27, 58884), (2571, 62964), (3625, 57350), (3625, 57366), (3625, 57814), (3625, 57750), (3625, 57622), (3625, 61462), (531, 57356), (41, 65046), (201, 65046), (3113, 57878), (2089, 58902), (4137, 60950), (57, 65030), (89, 65030), (153, 65030), (281, 65030), (3089, 57582), (2073, 58886), (4121, 58886), (8217, 7686), (49177, 7686), (32793, 32262)]
private def lf_4 : List (Nat × Nat) := [(57, 64518), (89, 64518), (153, 64518), (281, 64518), (537, 64518), (2073, 58374), (4121, 58374), (8217, 7174), (49177, 7174), (32793, 31750), (1043, 57868), (553, 64534), (713, 64534), (2601, 58374), (4649, 60438), (57, 63494), (89, 63494), (153, 63494), (281, 63494), (537, 63494), (8217, 6150), (49177, 6150), (32793, 30726), (1049, 63494), (2067, 58892), (1081, 63494), (1113, 63494), (1177, 63494), (1305, 63494), (1561, 63494), (5673, 59414), (9241, 6150)]
private def lf_5 : List (Nat × Nat) := [(50201, 6150), (33817, 30726), (3785, 57350), (3785, 57366), (3785, 57622), (3785, 61462), (41, 65494), (3273, 57878), (2249, 58902), (4137, 61398), (553, 64982), (2761, 58374), (4649, 60886), (5673, 59862), (1547, 63956), (1547, 61908), (51, 65228), (25, 57382), (7881, 57398), (7881, 57654), (25, 65062), (25, 64550), (25, 63526), (25, 61478), (7753, 57782), (25, 57446), (25, 65126), (25, 64614), (25, 63590), (25, 61542), (25, 57574), (8009, 57526)]
private def lf_6 : List (Nat × Nat) := [(25, 65254), (25, 64742), (25, 63718), (25, 61670), (25, 57830), (179, 65356), (25, 65510), (25, 64998), (25, 63974), (25, 61926), (11, 65492), (41, 65492), (523, 64980), (553, 64980), (2571, 62932), (3625, 61910), (4297, 60950), (4809, 60438), (5833, 59414), (3785, 57398), (3785, 57654), (3657, 57782), (3913, 57526), (2249, 57876), (4107, 61396), (4619, 60884), (2761, 58388), (6667, 58868), (6667, 58836), (2761, 62484), (25059, 7708), (1547, 20)]
private def lf_7 : List (Nat × Nat) := [(1547, 500), (1547, 468), (1547, 404), (1547, 276), (25059, 7700), (25059, 7188), (1547, 6164), (1547, 4116), (25059, 40476), (57345, 8190), (65505, 30), (64993, 542), (65473, 62), (64961, 574), (8193, 57342), (8675, 56860), (27, 8196), (1547, 8212), (1547, 8692), (1547, 8660), (1547, 8596), (1547, 8468), (10211, 49180), (9699, 49692), (1547, 14356), (1547, 12308), (24577, 8190), (27, 24580), (41443, 24092), (1547, 24596), (1547, 25076), (1547, 25044)]
private def lf_8 : List (Nat × Nat) := [(1547, 24980), (1547, 24852), (41443, 24084), (41443, 23572), (1547, 30740), (1547, 28692)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 64 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 64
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

private def g_s1 : Graph := extend g_0 0 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 12 5) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 6

private def g_s3 : Graph := extend g_s2 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 28 (extend g_s3 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 36 (extend g_s3 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 37 (extend g_s3 15 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 28 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1547) (b := 57364) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57844) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57812) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57748) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57620) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_2
  · exact sound deg 3 37 _ sub' cert_3
  · exact good_sound (a := 1547) (b := 63956) sub' (by decide)
  · exact good_sound (a := 1547) (b := 61908) sub' (by decide)
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 39 (extend g_s2 11 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s2 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 47 (extend g_s4 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 55 (extend g_s4 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 56 (extend g_s4 15 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 47 _ sub' cert_5
  · exact absurd (by decide) hn
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1547) (b := 57364) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57844) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57812) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57748) sub' (by decide)
  · exact good_sound (a := 1547) (b := 57620) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_6
  · exact sound deg 3 56 _ sub' cert_7
  · exact good_sound (a := 1547) (b := 63956) sub' (by decide)
  · exact good_sound (a := 1547) (b := 61908) sub' (by decide)
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact good_sound (a := 27) (b := 57348) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3593) (b := 57846) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 115) (b := 60940) sub' (by decide)
  · exact good_sound (a := 3593) (b := 57846) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 39 _ sub' cert_4
  · exact node_4 deg sub'
  · exact good_sound (a := 3721) (b := 57462) sub' (by decide)
  · exact good_sound (a := 3849) (b := 57462) sub' (by decide)
  · exact good_sound (a := 3593) (b := 57846) sub' (by decide)
  · exact good_sound (a := 3593) (b := 57846) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 11785) (b := 502) sub' (by decide)
  · exact good_sound (a := 52745) (b := 502) sub' (by decide)
  · exact good_sound (a := 36361) (b := 25078) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7689) (b := 57846) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 115) (b := 65036) sub' (by decide)
  · exact good_sound (a := 7689) (b := 57846) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact node_2 deg sub'
  · exact good_sound (a := 7817) (b := 57462) sub' (by decide)
  · exact good_sound (a := 7945) (b := 57462) sub' (by decide)
  · exact good_sound (a := 7689) (b := 57846) sub' (by decide)
  · exact good_sound (a := 7689) (b := 57846) sub' (by decide)
  · exact good_sound (a := 7689) (b := 57846) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15881) (b := 502) sub' (by decide)
  · exact good_sound (a := 56841) (b := 502) sub' (by decide)
  · exact good_sound (a := 40457) (b := 25078) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 58 (extend g_0 0 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 483) (b := 65052) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 481) (b := 65054) sub' (by decide)
  · exact good_sound (a := 449) (b := 65086) sub' (by decide)
  · exact good_sound (a := 385) (b := 65150) sub' (by decide)
  · exact good_sound (a := 257) (b := 65278) sub' (by decide)
  · exact good_sound (a := 2019) (b := 57372) sub' (by decide)
  · exact good_sound (a := 1507) (b := 57884) sub' (by decide)
  · exact good_sound (a := 6627) (b := 57884) sub' (by decide)
  · exact good_sound (a := 4579) (b := 60956) sub' (by decide)
  · exact sound deg 4 58 _ sub' cert_8
  · exact good_sound (a := 16867) (b := 15900) sub' (by decide)
  · exact good_sound (a := 33251) (b := 15900) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30326

theorem PEqualNP.Outside.L_lib_30326 : let N : List (List ℕ) := [[3, 4], [3, 5], [1, 13], [4, 9], [1, 2], [3, 6], [4, 7], [3, 8], [0, 4], [4, 10], [1, 11], [4, 12], [1, 4], [3, 14], [1, 15], [1, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30326.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
