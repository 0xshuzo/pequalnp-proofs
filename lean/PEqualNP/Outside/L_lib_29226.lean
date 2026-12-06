import Mathlib

namespace PEqualNP.Outside.L_lib_29226

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [6, 14], [15, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7], [7, 8, 16], [7, 8], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(5, [291, 275, 292, 275, 293, 0, 0, 294, 277, 295, 275, 296, 297, 275, 0, 298, 299, 282, 300]), (7, [230, 284, 82, 83, 84, 85, 86, 0, 0, 0, 230, 285, 230, 90, 286, 86, 287, 93, 2]), (9, [94, 288, 96, 97, 98, 99, 100, 100, 100, 0, 0, 289, 290, 103, 104, 100, 105, 80, 0]), (5, [274, 275, 274, 275, 274, 0, 0, 276, 277, 278, 274, 279, 274, 275, 0, 280, 281, 282, 283]), (7, [260, 261, 262, 263, 264, 265, 266, 0, 0, 0, 267, 268, 269, 87, 270, 266, 271, 272, 273]), (14, [251, 252, 251, 205, 251, 251, 0, 0, 253, 254, 251, 255, 251, 205, 0, 256, 257, 258, 259]), (13, [239, 240, 0, 0, 241, 242, 243, 243, 243, 244, 245, 246, 247, 0, 248, 243, 249, 243, 250]), (9, [67, 235, 69, 70, 71, 72, 73, 74, 73, 0, 0, 236, 237, 238, 78, 73, 79, 80, 0]), (12, [129, 0, 0, 130, 131, 231, 133, 232, 135, 136, 129, 129, 0, 233, 234, 139, 140, 82, 141]), (18, [0, 221, 119, 120, 121, 222, 223, 223, 224, 223, 0, 225, 226, 227, 228, 223, 229, 230, 0]), (4, [216, 107, 216, 107, 0, 0, 0, 217, 109, 218, 107, 111, 112, 107, 219, 114, 115, 116, 220]), (14, [204, 205, 206, 205, 207, 205, 0, 0, 208, 209, 205, 210, 211, 205, 0, 212, 213, 214, 215]), (7, [162, 193, 174, 194, 84, 85, 86, 0, 0, 0, 162, 195, 162, 196, 91, 86, 92, 93, 13]), (9, [197, 198, 199, 200, 98, 99, 100, 100, 100, 0, 0, 201, 202, 203, 104, 100, 105, 80, 0]), (9, [94, 187, 188, 189, 71, 72, 73, 74, 73, 0, 0, 190, 191, 192, 78, 73, 79, 80, 0]), (2, [176, 176, 0, 0, 0, 177, 109, 178, 179, 180, 176, 176, 181, 182, 183, 184, 185, 84, 186]), (12, [163, 0, 0, 164, 165, 166, 45, 167, 168, 169, 163, 163, 0, 170, 171, 172, 173, 174, 175]), (18, [0, 150, 151, 152, 153, 154, 155, 155, 156, 155, 0, 157, 158, 159, 160, 155, 161, 162, 0]), (7, [66, 81, 82, 83, 84, 85, 86, 0, 0, 0, 87, 88, 146, 147, 91, 86, 92, 93, 19]), (9, [94, 95, 96, 97, 98, 99, 100, 100, 100, 0, 0, 101, 148, 149, 104, 100, 105, 80, 0]), (9, [67, 142, 69, 70, 71, 72, 73, 74, 73, 0, 0, 143, 144, 145, 78, 73, 79, 80, 0]), (12, [129, 0, 0, 130, 131, 132, 133, 134, 135, 136, 129, 129, 0, 137, 138, 139, 140, 82, 141]), (18, [0, 118, 119, 120, 121, 122, 123, 123, 60, 123, 0, 124, 125, 126, 127, 123, 128, 66, 0]), (4, [106, 107, 106, 107, 0, 0, 0, 108, 109, 110, 107, 111, 112, 107, 113, 114, 115, 116, 117]), (7, [66, 81, 82, 83, 84, 85, 86, 0, 0, 0, 87, 88, 89, 90, 91, 86, 92, 93, 25]), (9, [94, 95, 96, 97, 98, 99, 100, 100, 100, 0, 0, 101, 102, 103, 104, 100, 105, 80, 0]), (9, [67, 68, 69, 70, 71, 72, 73, 74, 73, 0, 0, 75, 76, 77, 78, 73, 79, 80, 0]), (18, [0, 54, 55, 56, 57, 58, 59, 59, 60, 59, 0, 61, 62, 63, 64, 59, 65, 66, 0]), (4, [41, 42, 41, 43, 0, 0, 0, 44, 45, 46, 41, 47, 41, 48, 49, 50, 51, 52, 53]), (2, [30, 31, 0, 0, 0, 32, 31, 33, 31, 34, 30, 35, 30, 36, 37, 31, 38, 39, 40])]]

def leaves : List (List (Nat × Nat)) := [
  [(172506, 5125), (164166, 22193), (172378, 22181), (172378, 5765), (172506, 5637), (166214, 22193), (302033, 9222), (172378, 22149), (172378, 71301), (302033, 132102), (172506, 267269), (172522, 5141), (302017, 1046), (302017, 1054), (172394, 5781), (301761, 132374), (172522, 5653), (172522, 3093), (302017, 9238), (172394, 22165), (205162, 38549), (172394, 71317), (302017, 132118), (172522, 267285), (295646, 136449), (295644, 136449), (295640, 136449), (295632, 136449), (295648, 136449), (295616, 136449), (295744, 29867), (297694, 136449)],
  [(307930, 134405), (303836, 136449), (312000, 136449), (361152, 136449), (426816, 29867), (35653, 287930), (33502, 138497), (33604, 289979), (33496, 134407), (33616, 281775), (33504, 134431), (33600, 281791), (33472, 134431), (35550, 136449), (37696, 281791), (41692, 138497), (49856, 134431), (99136, 281791), (164672, 281791), (32990, 138241), (32988, 138241), (32984, 134151), (32976, 134151), (32992, 134175), (32960, 134175), (297813, 25770), (35038, 136193), (45274, 134149), (41180, 136193), (49344, 136193), (98496, 136193), (297813, 156842)],
  [(35669, 287914), (33758, 138241), (33756, 138241), (33752, 134151), (33744, 134151), (33760, 134175), (33728, 134175), (35806, 136193), (46042, 134149), (41948, 138241), (50112, 134175), (99264, 134175), (164328, 5141), (297925, 9242), (164200, 5781), (297669, 140570), (164328, 5653), (299973, 11290), (297925, 13338), (164200, 22165), (330437, 173338), (297669, 206106), (297925, 140314), (164328, 267285), (303810, 136453), (295748, 29867), (295640, 136453), (295632, 136453), (295648, 136453), (295616, 136453), (305858, 136453), (307906, 134405)],
  [(303808, 136453), (312000, 136453), (361152, 136453), (32988, 7169), (301785, 132358), (301777, 132358), (164184, 22177), (301761, 132358), (164184, 5761), (32988, 7937), (32988, 7681), (309953, 132358), (164184, 22145), (65756, 40705), (32988, 72705), (32988, 269313), (41794, 281789), (35652, 292027), (37700, 289979), (41792, 281791), (45250, 134149), (41152, 136193), (46018, 134149), (41920, 134175), (303818, 136469), (295764, 29867), (295624, 136469), (295760, 29867), (295648, 136469), (295616, 136469), (295744, 21685), (305866, 136469)],
  [(307914, 134421), (303816, 136469), (312000, 136469), (361152, 136469), (426816, 21685), (32972, 7169), (301769, 132374), (32972, 7953), (301793, 132374), (164192, 5761), (32972, 7937), (32972, 7681), (309961, 132374), (164192, 22145), (65740, 40705), (32972, 72705), (32972, 138241), (32972, 269313), (32976, 3079), (297701, 140570), (164192, 5765), (32976, 3847), (32976, 3591), (32976, 7175), (32976, 11271), (164192, 22149), (65744, 36615), (32976, 68615), (32976, 265223), (41802, 281781), (33620, 289963), (33608, 281783)],
  [(43850, 283829), (45898, 281781), (41800, 281783), (32974, 138241), (32968, 134167), (35022, 136193), (41164, 136193), (170817, 279734), (33742, 138241), (33740, 138241), (33736, 134167), (35790, 136193), (46026, 134165), (41932, 138241), (164288, 29739), (297941, 25642), (164288, 19503), (164288, 19519), (297685, 156970), (164288, 26154), (299989, 27690), (297941, 29738), (330453, 189738), (297685, 222506), (297941, 156714), (164288, 287786), (172520, 5141), (172392, 5781), (172520, 5653), (172392, 22165), (172520, 267285), (295618, 136477)],
  [(295648, 136477), (295616, 136477), (295744, 21693), (297666, 136477), (299714, 134429), (303832, 136453), (312000, 136477), (361152, 136477), (426816, 21693), (172356, 22177), (172356, 5761), (309977, 132358), (172356, 22145), (33602, 281789), (35650, 283837), (37698, 281789), (41688, 134407), (178497, 18102), (172482, 5133), (172496, 5133), (172512, 5133), (172480, 5133), (310209, 1038), (297933, 9218), (174402, 22197), (176448, 20149), (188864, 5133), (237888, 22197), (440641, 18102), (172488, 21557), (310217, 17462), (309961, 148790)],
  [(172488, 22069), (172488, 19509), (342729, 181558), (309961, 214326), (310217, 148534), (172488, 283701), (35029, 9738), (32962, 3597), (32980, 11787), (32984, 11271), (32976, 3599), (32992, 3599), (32960, 3599), (310089, 17590), (35010, 13833), (37058, 11269), (49344, 13833), (98496, 13833), (310089, 148662), (297173, 9738), (188872, 5173), (297941, 9258), (188744, 5813), (297685, 140586), (188872, 5685), (188872, 3125), (221512, 38581), (188744, 71349), (297941, 140330), (188872, 267317), (32962, 134173), (35010, 136221)],
  [(49344, 136221), (98496, 136221), (33730, 134173), (35778, 136221), (37826, 134173), (180672, 13355), (180672, 3119), (180672, 3135), (180544, 9898), (180672, 9770), (299989, 11306), (297941, 13354), (330453, 173354), (297685, 206122), (180672, 271402)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 30 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 30
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 17 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 29 (extend g_s1 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 28 (extend g_s1 12 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 8

private def g_s3 : Graph := extend g_s2 4 8

private def g_s4 : Graph := extend g_s3 2 8

private def g_s5 : Graph := extend g_s4 10 6

private def g_s6 : Graph := extend g_s5 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 27 (extend g_s6 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 26 (extend g_s6 7 18) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 27 _ sub' cert_2
  · exact good_sound (a := 32990) (b := 7937) sub' (by decide)
  · exact good_sound (a := 32988) (b := 7937) sub' (by decide)
  · exact good_sound (a := 32984) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32976) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32992) (b := 3871) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297797) (b := 25786) sub' (by decide)
  · exact good_sound (a := 35038) (b := 5889) sub' (by decide)
  · exact good_sound (a := 297797) (b := 29882) sub' (by decide)
  · exact good_sound (a := 41180) (b := 5889) sub' (by decide)
  · exact good_sound (a := 49344) (b := 5889) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact good_sound (a := 98496) (b := 5889) sub' (by decide)
  · exact good_sound (a := 164062) (b := 5889) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_3

private theorem node_5 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98398) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98396) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98392) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98384) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98400) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5889) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 157098) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 100446) (b := 5889) sub' (by decide)
  · exact good_sound (a := 102484) (b := 157098) sub' (by decide)
  · exact good_sound (a := 106588) (b := 5889) sub' (by decide)
  · exact good_sound (a := 114752) (b := 5889) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5889) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 229470) (b := 5889) sub' (by decide)
  · exact good_sound (a := 362581) (b := 157098) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 305883) (b := 132356) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18104) sub' (by decide)
  · exact good_sound (a := 297711) (b := 132368) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18080) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 164166) (b := 1664) sub' (by decide)
  · exact good_sound (a := 297695) (b := 132352) sub' (by decide)
  · exact good_sound (a := 164294) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 307931) (b := 134404) sub' (by decide)
  · exact good_sound (a := 297695) (b := 136448) sub' (by decide)
  · exact good_sound (a := 164166) (b := 26296) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18048) sub' (by decide)
  · exact good_sound (a := 330463) (b := 165120) sub' (by decide)
  · exact good_sound (a := 297695) (b := 197888) sub' (by decide)
  · exact good_sound (a := 297927) (b := 132096) sub' (by decide)
  · exact good_sound (a := 164294) (b := 263168) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact good_sound (a := 302017) (b := 1030) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172378) (b := 22181) sub' (by decide)
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact good_sound (a := 172506) (b := 5125) sub' (by decide)
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact good_sound (a := 172506) (b := 5125) sub' (by decide)
  · exact good_sound (a := 302017) (b := 9222) sub' (by decide)
  · exact good_sound (a := 172378) (b := 22149) sub' (by decide)
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)
  · exact good_sound (a := 172378) (b := 71301) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132102) sub' (by decide)
  · exact good_sound (a := 297669) (b := 140570) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 302017) (b := 1046) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 302017) (b := 1054) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172394) (b := 5781) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 172522) (b := 5653) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 172522) (b := 3093) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 302017) (b := 9238) sub' (by decide)
  · exact good_sound (a := 172394) (b := 22165) sub' (by decide)
  · exact good_sound (a := 205162) (b := 38549) sub' (by decide)
  · exact good_sound (a := 172394) (b := 71317) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132118) sub' (by decide)
  · exact good_sound (a := 172522) (b := 267285) sub' (by decide)

private def g_s7 : Graph := extend g_s1 12 17

private def g_s8 : Graph := extend g_s7 8 10

private def g_s9 : Graph := extend g_s8 4 17

private def g_s10 : Graph := extend g_s9 2 17

private def g_s11 : Graph := extend g_s10 10 6

private def g_s12 : Graph := extend g_s11 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 24 (extend g_s12 18 17) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 295902) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295900) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295896) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295888) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295904) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297950) (b := 136193) sub' (by decide)
  · exact good_sound (a := 308186) (b := 134149) sub' (by decide)
  · exact good_sound (a := 304092) (b := 136193) sub' (by decide)
  · exact good_sound (a := 312256) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 361408) (b := 136193) sub' (by decide)
  · exact sound deg 3 24 _ sub' cert_4
  · exact absurd rfl hne

private theorem node_11 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 26282) sub' (by decide)
  · exact good_sound (a := 98398) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98396) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98392) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98384) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98400) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 26026) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 100446) (b := 136193) sub' (by decide)
  · exact good_sound (a := 110682) (b := 134149) sub' (by decide)
  · exact good_sound (a := 106588) (b := 136193) sub' (by decide)
  · exact good_sound (a := 114752) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 494149) (b := 26026) sub' (by decide)
  · exact good_sound (a := 362581) (b := 26282) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 306139) (b := 132100) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18088) sub' (by decide)
  · exact good_sound (a := 297967) (b := 132112) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18080) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 164166) (b := 1664) sub' (by decide)
  · exact good_sound (a := 297695) (b := 1280) sub' (by decide)
  · exact good_sound (a := 164294) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 308187) (b := 134148) sub' (by decide)
  · exact good_sound (a := 297951) (b := 136192) sub' (by decide)
  · exact good_sound (a := 164166) (b := 26280) sub' (by decide)
  · exact good_sound (a := 164166) (b := 18048) sub' (by decide)
  · exact good_sound (a := 196934) (b := 34432) sub' (by decide)
  · exact good_sound (a := 164166) (b := 67200) sub' (by decide)
  · exact good_sound (a := 297951) (b := 132096) sub' (by decide)
  · exact good_sound (a := 164294) (b := 263168) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 433089) (b := 1030) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172378) (b := 22181) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 172506) (b := 5125) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 172506) (b := 5125) sub' (by decide)
  · exact good_sound (a := 433089) (b := 9222) sub' (by decide)
  · exact good_sound (a := 172378) (b := 22149) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 172378) (b := 71301) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 433089) (b := 1046) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 433089) (b := 1054) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172394) (b := 5781) sub' (by decide)
  · exact good_sound (a := 432833) (b := 1302) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5653) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 172522) (b := 3093) sub' (by decide)
  · exact good_sound (a := 172522) (b := 5141) sub' (by decide)
  · exact good_sound (a := 433089) (b := 9238) sub' (by decide)
  · exact good_sound (a := 172394) (b := 22165) sub' (by decide)
  · exact good_sound (a := 205162) (b := 38549) sub' (by decide)
  · exact good_sound (a := 172394) (b := 71317) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 172522) (b := 267285) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 26282) sub' (by decide)
  · exact good_sound (a := 33246) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33244) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33240) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33232) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33248) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33216) (b := 138241) sub' (by decide)
  · exact good_sound (a := 33216) (b := 138241) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 35294) (b := 136193) sub' (by decide)
  · exact good_sound (a := 37204) (b := 26282) sub' (by decide)
  · exact good_sound (a := 41436) (b := 136193) sub' (by decide)
  · exact good_sound (a := 49600) (b := 136193) sub' (by decide)
  · exact good_sound (a := 33216) (b := 138241) sub' (by decide)
  · exact good_sound (a := 98752) (b := 136193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 26282) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164318) (b := 5121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164182) (b := 22185) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_0
  · exact good_sound (a := 164190) (b := 22177) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_1
  · exact good_sound (a := 164190) (b := 5761) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 164318) (b := 5633) sub' (by decide)
  · exact good_sound (a := 164318) (b := 5121) sub' (by decide)
  · exact good_sound (a := 164318) (b := 7169) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 164182) (b := 30377) sub' (by decide)
  · exact good_sound (a := 164190) (b := 22145) sub' (by decide)
  · exact good_sound (a := 196958) (b := 38529) sub' (by decide)
  · exact good_sound (a := 164190) (b := 71297) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 164318) (b := 267265) sub' (by decide)

private def g_s13 : Graph := extend g_0 17 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 23 (extend g_s13 2 6) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 2 8

private def g_s15 : Graph := extend g_s14 4 8

private def g_s16 : Graph := extend g_s15 13 6

private def g_s17 : Graph := extend g_s16 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 22 (extend g_s17 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 21 (extend g_s17 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 20 (extend g_s17 7 18) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 22 _ sub' cert_6
  · exact good_sound (a := 41154) (b := 3845) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_7
  · exact good_sound (a := 32984) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32976) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32992) (b := 3871) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297797) (b := 25786) sub' (by decide)
  · exact good_sound (a := 299845) (b := 27834) sub' (by decide)
  · exact good_sound (a := 297797) (b := 29882) sub' (by decide)
  · exact good_sound (a := 297797) (b := 25786) sub' (by decide)
  · exact good_sound (a := 49344) (b := 140570) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact good_sound (a := 297797) (b := 91322) sub' (by decide)
  · exact good_sound (a := 297797) (b := 156858) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_8

private theorem node_16 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 157098) sub' (by decide)
  · exact good_sound (a := 106562) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98388) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98392) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98384) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98400) (b := 140570) sub' (by decide)
  · exact good_sound (a := 98368) (b := 157098) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 157098) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 100436) (b := 157098) sub' (by decide)
  · exact good_sound (a := 102484) (b := 157098) sub' (by decide)
  · exact good_sound (a := 106560) (b := 5893) sub' (by decide)
  · exact good_sound (a := 114752) (b := 140570) sub' (by decide)
  · exact good_sound (a := 98368) (b := 157098) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 229464) (b := 5893) sub' (by decide)
  · exact good_sound (a := 362581) (b := 157098) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164312) (b := 13315) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9218) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297709) (b := 140562) sub' (by decide)
  · exact good_sound (a := 164184) (b := 26274) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 164184) (b := 9858) sub' (by decide)
  · exact good_sound (a := 297693) (b := 140546) sub' (by decide)
  · exact good_sound (a := 164312) (b := 9730) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9218) sub' (by decide)
  · exact good_sound (a := 299973) (b := 11266) sub' (by decide)
  · exact good_sound (a := 297925) (b := 13314) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 164184) (b := 26242) sub' (by decide)
  · exact good_sound (a := 330461) (b := 173314) sub' (by decide)
  · exact good_sound (a := 297693) (b := 206082) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140290) sub' (by decide)
  · exact good_sound (a := 164312) (b := 271362) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164200) (b := 5781) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 164328) (b := 5653) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact good_sound (a := 299973) (b := 11290) sub' (by decide)
  · exact good_sound (a := 297925) (b := 13338) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact good_sound (a := 164200) (b := 22165) sub' (by decide)
  · exact good_sound (a := 196968) (b := 38549) sub' (by decide)
  · exact good_sound (a := 164200) (b := 71317) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 164328) (b := 267285) sub' (by decide)

private def g_s18 : Graph := extend g_s13 2 17

private def g_s19 : Graph := extend g_s18 8 10

private def g_s20 : Graph := extend g_s19 4 17

private def g_s21 : Graph := extend g_s20 12 17

private def g_s22 : Graph := extend g_s21 13 6

private def g_s23 : Graph := extend g_s22 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 18 (extend g_s23 18 17) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 295902) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295900) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295896) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295888) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295904) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297950) (b := 136193) sub' (by decide)
  · exact good_sound (a := 308162) (b := 134149) sub' (by decide)
  · exact good_sound (a := 304064) (b := 136193) sub' (by decide)
  · exact good_sound (a := 312256) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 361408) (b := 136193) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_9
  · exact absurd rfl hne

private theorem node_22 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 26282) sub' (by decide)
  · exact good_sound (a := 98398) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98396) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98392) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98384) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98400) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 26026) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 100446) (b := 136193) sub' (by decide)
  · exact good_sound (a := 110658) (b := 134149) sub' (by decide)
  · exact good_sound (a := 106560) (b := 136193) sub' (by decide)
  · exact good_sound (a := 114752) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 494149) (b := 26026) sub' (by decide)
  · exact good_sound (a := 362581) (b := 26282) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164312) (b := 13315) sub' (by decide)
  · exact good_sound (a := 297949) (b := 9218) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297965) (b := 140306) sub' (by decide)
  · exact good_sound (a := 164184) (b := 26274) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 164184) (b := 9858) sub' (by decide)
  · exact good_sound (a := 297693) (b := 9474) sub' (by decide)
  · exact good_sound (a := 164312) (b := 9730) sub' (by decide)
  · exact good_sound (a := 297949) (b := 9218) sub' (by decide)
  · exact good_sound (a := 299997) (b := 11266) sub' (by decide)
  · exact good_sound (a := 297949) (b := 13314) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 164184) (b := 26242) sub' (by decide)
  · exact good_sound (a := 196952) (b := 42626) sub' (by decide)
  · exact good_sound (a := 164184) (b := 75394) sub' (by decide)
  · exact good_sound (a := 297949) (b := 140290) sub' (by decide)
  · exact good_sound (a := 164312) (b := 271362) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164312) (b := 5121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 302041) (b := 132102) sub' (by decide)
  · exact good_sound (a := 302033) (b := 132102) sub' (by decide)
  · exact good_sound (a := 164184) (b := 22177) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132102) sub' (by decide)
  · exact good_sound (a := 164184) (b := 5761) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132102) sub' (by decide)
  · exact good_sound (a := 164312) (b := 5633) sub' (by decide)
  · exact good_sound (a := 164312) (b := 5121) sub' (by decide)
  · exact good_sound (a := 164312) (b := 7169) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 310233) (b := 132102) sub' (by decide)
  · exact good_sound (a := 164184) (b := 22145) sub' (by decide)
  · exact good_sound (a := 196952) (b := 38529) sub' (by decide)
  · exact good_sound (a := 164184) (b := 71297) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 164312) (b := 267265) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164328) (b := 3095) sub' (by decide)
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 428997) (b := 9242) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164200) (b := 5781) sub' (by decide)
  · exact good_sound (a := 428741) (b := 9498) sub' (by decide)
  · exact good_sound (a := 164328) (b := 5653) sub' (by decide)
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164328) (b := 3093) sub' (by decide)
  · exact good_sound (a := 164328) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164328) (b := 11287) sub' (by decide)
  · exact good_sound (a := 164200) (b := 22165) sub' (by decide)
  · exact good_sound (a := 196968) (b := 38549) sub' (by decide)
  · exact good_sound (a := 164200) (b := 71317) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 164328) (b := 267285) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 26282) sub' (by decide)
  · exact good_sound (a := 41434) (b := 134149) sub' (by decide)
  · exact good_sound (a := 33108) (b := 28331) sub' (by decide)
  · exact good_sound (a := 33240) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33232) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33248) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 43482) (b := 136197) sub' (by decide)
  · exact good_sound (a := 45530) (b := 134149) sub' (by decide)
  · exact good_sound (a := 41432) (b := 136197) sub' (by decide)
  · exact good_sound (a := 49600) (b := 136197) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact good_sound (a := 98752) (b := 136197) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 26282) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164312) (b := 5125) sub' (by decide)
  · exact good_sound (a := 164312) (b := 3079) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164184) (b := 22181) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_5
  · exact good_sound (a := 164184) (b := 5765) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 164312) (b := 5637) sub' (by decide)
  · exact good_sound (a := 164312) (b := 5125) sub' (by decide)
  · exact good_sound (a := 164312) (b := 3077) sub' (by decide)
  · exact good_sound (a := 164312) (b := 5125) sub' (by decide)
  · exact good_sound (a := 164312) (b := 11271) sub' (by decide)
  · exact good_sound (a := 164184) (b := 22149) sub' (by decide)
  · exact good_sound (a := 196952) (b := 38533) sub' (by decide)
  · exact good_sound (a := 164184) (b := 71301) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 164312) (b := 267269) sub' (by decide)

private def g_s24 : Graph := extend g_0 17 5

private def g_s25 : Graph := extend g_s24 3 6

private def g_s26 : Graph := extend g_s25 4 8

private def g_s27 : Graph := extend g_s26 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 17 (extend g_s27 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 16 (extend g_s27 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 15 (extend g_s27 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 14 (extend g_s27 7 18) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 17 _ sub' cert_10
  · exact good_sound (a := 41162) (b := 3861) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_11
  · exact good_sound (a := 32968) (b := 3863) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_12
  · exact good_sound (a := 32992) (b := 3871) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297813) (b := 25770) sub' (by decide)
  · exact good_sound (a := 43210) (b := 5909) sub' (by decide)
  · exact good_sound (a := 45258) (b := 3861) sub' (by decide)
  · exact good_sound (a := 41160) (b := 5909) sub' (by decide)
  · exact good_sound (a := 49344) (b := 5909) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact good_sound (a := 98496) (b := 5909) sub' (by decide)
  · exact good_sound (a := 164064) (b := 5909) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_13

private theorem node_26 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 157098) sub' (by decide)
  · exact good_sound (a := 106570) (b := 5909) sub' (by decide)
  · exact good_sound (a := 98388) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98376) (b := 5909) sub' (by decide)
  · exact good_sound (a := 98384) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98400) (b := 5909) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5909) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 157098) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 108618) (b := 5909) sub' (by decide)
  · exact good_sound (a := 110666) (b := 3861) sub' (by decide)
  · exact good_sound (a := 106568) (b := 5909) sub' (by decide)
  · exact good_sound (a := 114752) (b := 5909) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5909) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 229472) (b := 5909) sub' (by decide)
  · exact good_sound (a := 362581) (b := 157098) sub' (by decide)

private def g_s28 : Graph := extend g_s25 4 17

private def g_s29 : Graph := extend g_s28 2 17

private def g_s30 : Graph := extend g_s29 8 10

private def g_s31 : Graph := extend g_s30 12 17

private def g_s32 : Graph := extend g_s31 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 12 (extend g_s32 18 17) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 295886) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295884) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295880) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295888) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295904) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297934) (b := 136193) sub' (by decide)
  · exact good_sound (a := 308170) (b := 134165) sub' (by decide)
  · exact good_sound (a := 304076) (b := 136193) sub' (by decide)
  · exact good_sound (a := 312256) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 361408) (b := 136193) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_14
  · exact absurd rfl hne

private theorem node_31 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 498241) (b := 17846) sub' (by decide)
  · exact good_sound (a := 98382) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98380) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98376) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98384) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98400) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 498241) (b := 17846) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 100430) (b := 136193) sub' (by decide)
  · exact good_sound (a := 110666) (b := 134165) sub' (by decide)
  · exact good_sound (a := 106572) (b := 136193) sub' (by decide)
  · exact good_sound (a := 114752) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 498241) (b := 17846) sub' (by decide)
  · exact good_sound (a := 498241) (b := 17846) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164320) (b := 5121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 302025) (b := 132118) sub' (by decide)
  · exact good_sound (a := 302033) (b := 132102) sub' (by decide)
  · exact good_sound (a := 302049) (b := 132118) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132118) sub' (by decide)
  · exact good_sound (a := 164192) (b := 5761) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132118) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5633) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5121) sub' (by decide)
  · exact good_sound (a := 164320) (b := 7169) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 310217) (b := 132118) sub' (by decide)
  · exact good_sound (a := 164192) (b := 22145) sub' (by decide)
  · exact good_sound (a := 196960) (b := 38529) sub' (by decide)
  · exact good_sound (a := 164192) (b := 71297) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 164320) (b := 267265) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 26282) sub' (by decide)
  · exact good_sound (a := 41418) (b := 134165) sub' (by decide)
  · exact good_sound (a := 33108) (b := 28331) sub' (by decide)
  · exact good_sound (a := 33224) (b := 134167) sub' (by decide)
  · exact good_sound (a := 33232) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33248) (b := 134175) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134175) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134175) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_30 deg sub'
  · exact good_sound (a := 43466) (b := 136213) sub' (by decide)
  · exact good_sound (a := 45514) (b := 134165) sub' (by decide)
  · exact good_sound (a := 41416) (b := 136213) sub' (by decide)
  · exact good_sound (a := 49600) (b := 136213) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134175) sub' (by decide)
  · exact good_sound (a := 98752) (b := 136213) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 26282) sub' (by decide)

private theorem node_28 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 164320) (b := 3079) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297957) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5125) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5125) sub' (by decide)
  · exact good_sound (a := 164320) (b := 13317) sub' (by decide)
  · exact good_sound (a := 164192) (b := 22149) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 164192) (b := 71301) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164320) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164320) (b := 3095) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164320) (b := 3103) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 164192) (b := 5781) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 164320) (b := 5653) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164320) (b := 3093) sub' (by decide)
  · exact good_sound (a := 164320) (b := 5141) sub' (by decide)
  · exact good_sound (a := 164320) (b := 13333) sub' (by decide)
  · exact good_sound (a := 164192) (b := 22165) sub' (by decide)
  · exact good_sound (a := 196960) (b := 38549) sub' (by decide)
  · exact good_sound (a := 164192) (b := 71317) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 164320) (b := 267285) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 164320) (b := 13323) sub' (by decide)
  · exact good_sound (a := 297941) (b := 9226) sub' (by decide)
  · exact good_sound (a := 164320) (b := 3087) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_25 deg sub'
  · exact good_sound (a := 164192) (b := 9866) sub' (by decide)
  · exact good_sound (a := 297685) (b := 140554) sub' (by decide)
  · exact good_sound (a := 164320) (b := 9738) sub' (by decide)
  · exact good_sound (a := 297941) (b := 9226) sub' (by decide)
  · exact good_sound (a := 299989) (b := 11274) sub' (by decide)
  · exact good_sound (a := 297941) (b := 13322) sub' (by decide)
  · exact good_sound (a := 297941) (b := 9226) sub' (by decide)
  · exact good_sound (a := 164192) (b := 26250) sub' (by decide)
  · exact good_sound (a := 330453) (b := 173322) sub' (by decide)
  · exact good_sound (a := 297685) (b := 206090) sub' (by decide)
  · exact good_sound (a := 297941) (b := 140298) sub' (by decide)
  · exact good_sound (a := 164320) (b := 271370) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 11 (extend g_0 17 7) = true := by
  decide +kernel

private def g_s33 : Graph := extend g_0 17 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 10 (extend g_s33 2 6) = true := by
  decide +kernel

private def g_s34 : Graph := extend g_s33 2 8

private def g_s35 : Graph := extend g_s34 1 6

private def g_s36 : Graph := extend g_s35 4 8

private def g_s37 : Graph := extend g_s36 10 6

private def g_s38 : Graph := extend g_s37 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 9 (extend g_s38 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 8 (extend g_s38 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 7 (extend g_s38 7 18) = true := by
  decide +kernel

private theorem node_38 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 9 _ sub' cert_17
  · exact good_sound (a := 32962) (b := 3869) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_18
  · exact good_sound (a := 32984) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32976) (b := 3847) sub' (by decide)
  · exact good_sound (a := 32992) (b := 3871) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297797) (b := 25786) sub' (by decide)
  · exact good_sound (a := 35010) (b := 5893) sub' (by decide)
  · exact good_sound (a := 37058) (b := 3845) sub' (by decide)
  · exact good_sound (a := 41176) (b := 5893) sub' (by decide)
  · exact good_sound (a := 49344) (b := 5893) sub' (by decide)
  · exact good_sound (a := 32960) (b := 3871) sub' (by decide)
  · exact good_sound (a := 98496) (b := 5893) sub' (by decide)
  · exact good_sound (a := 172248) (b := 5893) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_19

private theorem node_37 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98370) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98388) (b := 157098) sub' (by decide)
  · exact good_sound (a := 98392) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98384) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98400) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5893) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 157098) sub' (by decide)
  · exact node_38 deg sub'
  · exact good_sound (a := 100418) (b := 5893) sub' (by decide)
  · exact good_sound (a := 102466) (b := 3845) sub' (by decide)
  · exact good_sound (a := 106584) (b := 5893) sub' (by decide)
  · exact good_sound (a := 114752) (b := 5893) sub' (by decide)
  · exact good_sound (a := 98368) (b := 5893) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 237656) (b := 5893) sub' (by decide)
  · exact good_sound (a := 362581) (b := 157098) sub' (by decide)

private theorem node_36 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297667) (b := 132380) sub' (by decide)
  · exact good_sound (a := 297667) (b := 132376) sub' (by decide)
  · exact good_sound (a := 297667) (b := 132368) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18080) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 172356) (b := 1664) sub' (by decide)
  · exact good_sound (a := 297667) (b := 132352) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 299715) (b := 134428) sub' (by decide)
  · exact good_sound (a := 297667) (b := 136476) sub' (by decide)
  · exact good_sound (a := 297667) (b := 140572) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18048) sub' (by decide)
  · exact good_sound (a := 330435) (b := 165120) sub' (by decide)
  · exact good_sound (a := 297667) (b := 197888) sub' (by decide)
  · exact good_sound (a := 297923) (b := 132096) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263168) sub' (by decide)

private theorem node_35 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172392) (b := 5781) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 172520) (b := 5653) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 172520) (b := 3093) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 297925) (b := 9242) sub' (by decide)
  · exact good_sound (a := 172392) (b := 22165) sub' (by decide)
  · exact good_sound (a := 205160) (b := 38549) sub' (by decide)
  · exact good_sound (a := 172392) (b := 71317) sub' (by decide)
  · exact good_sound (a := 297925) (b := 140314) sub' (by decide)
  · exact good_sound (a := 172520) (b := 267285) sub' (by decide)

private theorem node_34 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172484) (b := 5123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18106) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18098) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18082) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 172356) (b := 1666) sub' (by decide)
  · exact good_sound (a := 297693) (b := 132354) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1538) sub' (by decide)
  · exact good_sound (a := 297925) (b := 1026) sub' (by decide)
  · exact good_sound (a := 299973) (b := 3074) sub' (by decide)
  · exact good_sound (a := 297925) (b := 5122) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18050) sub' (by decide)
  · exact good_sound (a := 330461) (b := 165122) sub' (by decide)
  · exact good_sound (a := 297693) (b := 197890) sub' (by decide)
  · exact good_sound (a := 297925) (b := 132098) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263170) sub' (by decide)

private def g_s39 : Graph := extend g_s33 2 13

private def g_s40 : Graph := extend g_s39 1 6

private def g_s41 : Graph := extend g_s40 10 6

private def g_s42 : Graph := extend g_s41 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 6 (extend g_s42 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 5 (extend g_s42 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 4 (extend g_s42 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 3 (extend g_s42 3 14) = true := by
  decide +kernel

private theorem node_42 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 178505) (b := 18102) sub' (by decide)
  · exact good_sound (a := 172362) (b := 22197) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_20
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172360) (b := 22197) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_21
  · exact good_sound (a := 172360) (b := 22197) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_22
  · exact good_sound (a := 297941) (b := 9226) sub' (by decide)
  · exact good_sound (a := 174410) (b := 22197) sub' (by decide)
  · exact good_sound (a := 176456) (b := 20149) sub' (by decide)
  · exact good_sound (a := 172360) (b := 22197) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_23
  · exact good_sound (a := 172360) (b := 22197) sub' (by decide)
  · exact good_sound (a := 237896) (b := 22197) sub' (by decide)
  · exact good_sound (a := 172360) (b := 22197) sub' (by decide)
  · exact good_sound (a := 440649) (b := 18102) sub' (by decide)

private theorem node_41 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172484) (b := 5121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 22201) sub' (by decide)
  · exact good_sound (a := 172356) (b := 22193) sub' (by decide)
  · exact good_sound (a := 172356) (b := 22177) sub' (by decide)
  · exact good_sound (a := 302017) (b := 9222) sub' (by decide)
  · exact good_sound (a := 172356) (b := 5761) sub' (by decide)
  · exact good_sound (a := 302017) (b := 9222) sub' (by decide)
  · exact good_sound (a := 172484) (b := 5633) sub' (by decide)
  · exact good_sound (a := 172484) (b := 5121) sub' (by decide)
  · exact good_sound (a := 172484) (b := 7169) sub' (by decide)
  · exact absurd rfl hne
  · exact node_42 deg sub'
  · exact good_sound (a := 172356) (b := 22145) sub' (by decide)
  · exact good_sound (a := 205124) (b := 38529) sub' (by decide)
  · exact good_sound (a := 172356) (b := 71297) sub' (by decide)
  · exact good_sound (a := 433089) (b := 9222) sub' (by decide)
  · exact good_sound (a := 172484) (b := 267265) sub' (by decide)

private theorem node_40 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297923) (b := 9220) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18104) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18096) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18080) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 172356) (b := 1664) sub' (by decide)
  · exact good_sound (a := 297667) (b := 132352) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 299971) (b := 11268) sub' (by decide)
  · exact good_sound (a := 297923) (b := 13316) sub' (by decide)
  · exact good_sound (a := 297923) (b := 9220) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18048) sub' (by decide)
  · exact good_sound (a := 330435) (b := 165120) sub' (by decide)
  · exact good_sound (a := 297667) (b := 197888) sub' (by decide)
  · exact good_sound (a := 297923) (b := 132096) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263168) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172484) (b := 5123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18090) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18098) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18082) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 172356) (b := 1666) sub' (by decide)
  · exact good_sound (a := 297693) (b := 132354) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1538) sub' (by decide)
  · exact good_sound (a := 297949) (b := 1026) sub' (by decide)
  · exact good_sound (a := 299997) (b := 3074) sub' (by decide)
  · exact good_sound (a := 297949) (b := 5122) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18050) sub' (by decide)
  · exact good_sound (a := 330461) (b := 165122) sub' (by decide)
  · exact good_sound (a := 297693) (b := 197890) sub' (by decide)
  · exact good_sound (a := 297949) (b := 132098) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263170) sub' (by decide)

private def g_s43 : Graph := extend g_s33 2 17

private def g_s44 : Graph := extend g_s43 1 6

private def g_s45 : Graph := extend g_s44 8 10

private def g_s46 : Graph := extend g_s45 4 17

private def g_s47 : Graph := extend g_s46 10 6

private def g_s48 : Graph := extend g_s47 12 17

private def g_s49 : Graph := extend g_s48 16 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 1 (extend g_s49 18 17) = true := by
  decide +kernel

private theorem node_49 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 295874) (b := 136221) sub' (by decide)
  · exact good_sound (a := 295900) (b := 136193) sub' (by decide)
  · exact good_sound (a := 295896) (b := 136197) sub' (by decide)
  · exact good_sound (a := 295888) (b := 136197) sub' (by decide)
  · exact good_sound (a := 295904) (b := 136221) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297922) (b := 136221) sub' (by decide)
  · exact good_sound (a := 299970) (b := 134173) sub' (by decide)
  · exact good_sound (a := 304092) (b := 136193) sub' (by decide)
  · exact good_sound (a := 312256) (b := 136221) sub' (by decide)
  · exact good_sound (a := 295872) (b := 134175) sub' (by decide)
  · exact good_sound (a := 361408) (b := 136221) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_24
  · exact absurd rfl hne

private theorem node_48 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 100437) (b := 26282) sub' (by decide)
  · exact good_sound (a := 98370) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98396) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98392) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98384) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98400) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 363093) (b := 26026) sub' (by decide)
  · exact node_49 deg sub'
  · exact good_sound (a := 100418) (b := 136193) sub' (by decide)
  · exact good_sound (a := 102466) (b := 134149) sub' (by decide)
  · exact good_sound (a := 106588) (b := 136193) sub' (by decide)
  · exact good_sound (a := 114752) (b := 136193) sub' (by decide)
  · exact good_sound (a := 98368) (b := 136193) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 494149) (b := 26026) sub' (by decide)
  · exact good_sound (a := 362581) (b := 26282) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172484) (b := 5121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 22201) sub' (by decide)
  · exact good_sound (a := 172356) (b := 22193) sub' (by decide)
  · exact good_sound (a := 172356) (b := 22177) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132102) sub' (by decide)
  · exact good_sound (a := 172356) (b := 5761) sub' (by decide)
  · exact good_sound (a := 302017) (b := 132102) sub' (by decide)
  · exact good_sound (a := 172484) (b := 5633) sub' (by decide)
  · exact good_sound (a := 172484) (b := 5121) sub' (by decide)
  · exact good_sound (a := 172484) (b := 7169) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 310233) (b := 132102) sub' (by decide)
  · exact good_sound (a := 172356) (b := 22145) sub' (by decide)
  · exact good_sound (a := 205124) (b := 38529) sub' (by decide)
  · exact good_sound (a := 172356) (b := 71297) sub' (by decide)
  · exact node_48 deg sub'
  · exact good_sound (a := 172484) (b := 267265) sub' (by decide)

private theorem node_46 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297923) (b := 132124) sub' (by decide)
  · exact good_sound (a := 297923) (b := 132120) sub' (by decide)
  · exact good_sound (a := 297923) (b := 132112) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18080) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 172356) (b := 1664) sub' (by decide)
  · exact good_sound (a := 297667) (b := 1280) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1536) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 299971) (b := 134172) sub' (by decide)
  · exact good_sound (a := 297923) (b := 136220) sub' (by decide)
  · exact good_sound (a := 297923) (b := 140316) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18048) sub' (by decide)
  · exact good_sound (a := 205124) (b := 34432) sub' (by decide)
  · exact good_sound (a := 172356) (b := 67200) sub' (by decide)
  · exact good_sound (a := 297923) (b := 132096) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263168) sub' (by decide)

private theorem node_45 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 172520) (b := 3095) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 428997) (b := 9242) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172392) (b := 5781) sub' (by decide)
  · exact good_sound (a := 428741) (b := 9498) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5653) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 172520) (b := 3093) sub' (by decide)
  · exact good_sound (a := 172520) (b := 5141) sub' (by decide)
  · exact good_sound (a := 428997) (b := 9242) sub' (by decide)
  · exact good_sound (a := 172392) (b := 22165) sub' (by decide)
  · exact good_sound (a := 205160) (b := 38549) sub' (by decide)
  · exact good_sound (a := 172392) (b := 71317) sub' (by decide)
  · exact node_46 deg sub'
  · exact good_sound (a := 172520) (b := 267285) sub' (by decide)

private theorem node_44 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 26282) sub' (by decide)
  · exact good_sound (a := 33218) (b := 134149) sub' (by decide)
  · exact good_sound (a := 33108) (b := 28331) sub' (by decide)
  · exact good_sound (a := 33240) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33232) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33248) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_45 deg sub'
  · exact good_sound (a := 35266) (b := 136197) sub' (by decide)
  · exact good_sound (a := 37314) (b := 134149) sub' (by decide)
  · exact good_sound (a := 41432) (b := 136197) sub' (by decide)
  · exact good_sound (a := 49600) (b := 136197) sub' (by decide)
  · exact good_sound (a := 33216) (b := 134151) sub' (by decide)
  · exact good_sound (a := 98752) (b := 136197) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 26282) sub' (by decide)

private theorem node_43 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172484) (b := 5123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18090) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18098) sub' (by decide)
  · exact good_sound (a := 172356) (b := 18082) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 172356) (b := 1666) sub' (by decide)
  · exact good_sound (a := 297693) (b := 132354) sub' (by decide)
  · exact good_sound (a := 172484) (b := 1538) sub' (by decide)
  · exact good_sound (a := 297949) (b := 1026) sub' (by decide)
  · exact good_sound (a := 299997) (b := 3074) sub' (by decide)
  · exact good_sound (a := 297949) (b := 5122) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 172356) (b := 18050) sub' (by decide)
  · exact good_sound (a := 330461) (b := 165122) sub' (by decide)
  · exact good_sound (a := 297693) (b := 197890) sub' (by decide)
  · exact good_sound (a := 297949) (b := 132098) sub' (by decide)
  · exact good_sound (a := 172484) (b := 263170) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 172504) (b := 5125) sub' (by decide)
  · exact good_sound (a := 172504) (b := 3079) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 172376) (b := 22181) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_16
  · exact good_sound (a := 172376) (b := 5765) sub' (by decide)
  · exact node_34 deg sub'
  · exact good_sound (a := 172504) (b := 5637) sub' (by decide)
  · exact good_sound (a := 172504) (b := 5125) sub' (by decide)
  · exact good_sound (a := 172504) (b := 3077) sub' (by decide)
  · exact good_sound (a := 172504) (b := 5125) sub' (by decide)
  · exact node_39 deg sub'
  · exact good_sound (a := 172376) (b := 22149) sub' (by decide)
  · exact good_sound (a := 205144) (b := 38533) sub' (by decide)
  · exact good_sound (a := 172376) (b := 71301) sub' (by decide)
  · exact node_43 deg sub'
  · exact good_sound (a := 172504) (b := 267269) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 0 (extend g_0 17 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 166229) (b := 26282) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 164180) (b := 26282) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 164176) (b := 26282) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 164160) (b := 26282) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_15
  · exact good_sound (a := 164160) (b := 26282) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 166228) (b := 26282) sub' (by decide)
  · exact good_sound (a := 168276) (b := 26282) sub' (by decide)
  · exact node_33 deg sub'
  · exact sound deg 2 0 _ sub' cert_25
  · exact good_sound (a := 164160) (b := 26282) sub' (by decide)
  · exact good_sound (a := 229696) (b := 26282) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 428373) (b := 26282) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29226

theorem PEqualNP.Outside.L_lib_29226 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 6], [6, 14], [15, 16], [8, 9], [9, 17], [10, 18], [0, 1], [1, 2, 12], [1, 2], [2, 3], [6, 7], [7, 8, 16], [7, 8], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29226.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
