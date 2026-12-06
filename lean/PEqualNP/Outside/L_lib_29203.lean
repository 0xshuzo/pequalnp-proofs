import Mathlib

namespace PEqualNP.Outside.L_lib_29203

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 9 && b.testBit 10 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(11, [239, 240, 241, 0, 0, 242, 243, 244, 245, 1, 263, 0, 264]), (2, [246, 247, 0, 0, 3, 257, 258, 259, 260, 261, 0, 262, 2]), (3, [248, 249, 250, 0, 0, 251, 252, 253, 254, 250, 117, 118, 0]), (3, [248, 249, 250, 0, 0, 251, 252, 253, 254, 250, 255, 256, 0]), (2, [226, 227, 0, 0, 98, 228, 6, 107, 108, 238, 0, 110, 5]), (3, [229, 230, 231, 0, 0, 232, 233, 234, 235, 231, 117, 118, 0]), (3, [229, 230, 231, 0, 0, 232, 233, 234, 235, 231, 236, 237, 0]), (3, [221, 177, 178, 0, 0, 222, 223, 224, 225, 178, 117, 118, 0]), (1, [217, 0, 0, 217, 208, 217, 218, 219, 220, 0, 217, 208, 217]), (1, [207, 0, 0, 207, 208, 207, 209, 210, 10, 0, 207, 216, 207]), (7, [211, 0, 212, 211, 213, 211, 214, 0, 0, 212, 211, 215, 211]), (0, [0, 0, 12, 202, 203, 202, 204, 0, 205, 64, 202, 206, 202]), (1, [196, 0, 0, 196, 197, 196, 198, 199, 200, 0, 196, 201, 196]), (12, [190, 191, 192, 102, 0, 0, 193, 194, 195, 192, 102, 106, 0]), (5, [0, 80, 49, 185, 185, 0, 0, 186, 187, 49, 185, 188, 189]), (2, [153, 154, 0, 0, 182, 106, 183, 157, 158, 159, 0, 184, 161]), (2, [162, 154, 0, 0, 164, 102, 165, 166, 167, 159, 0, 169, 17]), (3, [176, 177, 178, 0, 0, 179, 170, 180, 181, 178, 117, 118, 0]), (2, [153, 163, 0, 0, 174, 106, 156, 157, 158, 168, 0, 175, 161]), (2, [162, 163, 0, 0, 164, 102, 165, 166, 167, 168, 0, 169, 20]), (3, [170, 171, 172, 0, 0, 173, 170, 170, 170, 172, 117, 118, 0]), (5, [0, 80, 81, 49, 52, 0, 0, 83, 84, 49, 52, 52, 49]), (2, [153, 154, 0, 0, 155, 106, 156, 157, 158, 159, 0, 160, 161]), (1, [133, 0, 0, 147, 148, 139, 149, 150, 147, 0, 147, 151, 152]), (0, [0, 0, 142, 64, 143, 143, 144, 0, 145, 64, 143, 143, 146]), (1, [135, 0, 0, 135, 136, 135, 137, 138, 139, 0, 135, 140, 141]), (1, [129, 0, 0, 130, 131, 131, 131, 132, 133, 0, 131, 131, 134]), (7, [125, 0, 126, 69, 125, 127, 128, 0, 0, 69, 125, 125, 69]), (0, [0, 0, 121, 64, 122, 64, 123, 0, 124, 64, 122, 122, 64]), (5, [0, 80, 81, 49, 52, 0, 0, 119, 120, 49, 52, 52, 49]), (2, [96, 97, 0, 0, 98, 33, 32, 107, 108, 109, 0, 110, 31]), (3, [111, 112, 113, 0, 0, 114, 114, 115, 116, 113, 117, 118, 0])],
    [(12, [99, 100, 101, 88, 0, 0, 103, 104, 105, 101, 88, 92, 0]), (12, [99, 100, 101, 102, 0, 0, 103, 104, 105, 101, 102, 106, 0]), (8, [71, 0, 0, 71, 72, 71, 35, 71, 0, 50, 71, 95, 71]), (9, [73, 74, 0, 0, 75, 76, 77, 78, 79, 0, 36, 93, 94]), (12, [37, 86, 87, 88, 0, 0, 89, 90, 91, 87, 88, 92, 0]), (5, [0, 80, 81, 82, 52, 0, 0, 83, 84, 49, 82, 85, 82]), (7, [66, 0, 67, 66, 68, 66, 68, 0, 0, 69, 66, 70, 66]), (0, [0, 0, 60, 61, 62, 61, 62, 0, 63, 64, 61, 65, 61]), (12, [52, 53, 54, 55, 0, 0, 56, 57, 58, 54, 55, 59, 0]), (8, [48, 0, 0, 48, 49, 48, 49, 48, 0, 50, 48, 51, 48]), (6, [0, 0, 43, 44, 45, 44, 0, 46, 47, 44, 45, 45, 44])]]

def leaves : List (List (Nat × Nat)) := [
  [(4651, 3156), (4712, 3094), (4655, 3152), (4651, 3540), (4651, 3412), (598, 5545), (4652, 3537), (5033, 3158), (598, 7593), (4623, 3120), (4622, 3120), (4620, 3120), (564, 5128), (4687, 3120), (4750, 3120), (4876, 3120), (564, 7176), (4778, 3157), (598, 5161), (4782, 3153), (4778, 3413), (4649, 3158), (598, 7209), (598, 5289), (4906, 3285), (4908, 3281), (4777, 3158), (598, 7337), (582, 5545), (582, 1465), (515, 1144), (514, 1469)],
  [(528, 5224), (547, 1112), (578, 5549), (642, 5224), (770, 5224), (4654, 3537), (4619, 3124), (583, 5160), (4619, 3508), (4619, 3380), (583, 7208), (4622, 3569), (4620, 3569), (583, 5128), (4680, 3509), (5064, 3127), (4936, 3127), (583, 7176), (2560, 5224), (4643, 1112), (582, 7593), (519, 1144), (518, 1144), (532, 5224), (4623, 3184), (4622, 3184), (4620, 3184), (551, 5128), (4682, 3509), (4750, 3184), (4876, 3184), (551, 7176)],
  [(646, 5224), (772, 5224), (516, 1144), (2564, 5224), (527, 3184), (526, 3184), (524, 3184), (4628, 1128), (654, 3184), (780, 3184), (4628, 1032), (4628, 3080), (4623, 3504), (4623, 3376), (4746, 3157), (4750, 3153), (4750, 3185), (4750, 3409), (4876, 3281), (4874, 3285), (4876, 3249), (4876, 3313), (4628, 1035), (5029, 1114), (909, 3186), (4628, 1163), (4628, 1291), (909, 7282), (4628, 1067), (941, 3154), (4628, 1131), (4628, 1195)],
  [(4628, 1323), (4628, 3115), (941, 7250), (650, 3125), (654, 3121), (654, 3185), (654, 3377), (654, 7217), (4628, 1290), (780, 3123), (4628, 1354), (4628, 1418), (4628, 3338), (780, 7219), (519, 7176), (518, 1465), (532, 7176), (580, 7176), (646, 7176), (772, 7176), (516, 1465), (2564, 1497), (6660, 1497), (519, 5128), (518, 1529), (532, 5128), (580, 5128), (646, 5128), (772, 5128), (516, 1529), (2564, 5128), (4628, 1481)],
  [(526, 3569), (524, 3569), (4628, 1513), (532, 5609), (2564, 5609), (4628, 1417), (526, 3505), (524, 3505), (4628, 1449), (4628, 1416), (4628, 1288), (532, 5545), (580, 5545), (2564, 5545), (519, 1080), (519, 3512), (519, 3384), (519, 3128), (519, 5176), (612, 7561), (4622, 3505), (4620, 3505), (4684, 3505), (551, 7560), (551, 7432), (900, 5163), (4653, 3154), (900, 5227), (4653, 3282), (4653, 3410), (900, 7211), (646, 5161)],
  [(646, 1113), (646, 5225), (646, 7465), (646, 7209), (772, 5163), (5037, 3154), (772, 5227), (772, 5291), (772, 5289), (4781, 3410), (772, 1241), (772, 5353), (772, 7337), (772, 7211), (2564, 5163), (2564, 5227), (2564, 5291), (2564, 5419), (4628, 3465), (4628, 3497), (4628, 3529), (4628, 3464), (4628, 3336), (519, 5240), (518, 5240), (551, 5208), (527, 7280), (526, 7280), (524, 7280), (559, 7248), (586, 3509), (654, 7280)],
  [(780, 7280), (583, 1032), (583, 3080), (516, 5240), (634, 3461), (4632, 3078), (571, 3076), (602, 3493), (4632, 3525), (571, 3460), (571, 3332), (519, 5144), (518, 5144), (527, 7184), (526, 7184), (524, 7184), (559, 7184), (591, 7184), (654, 7184), (780, 7184), (567, 1032), (567, 3080), (551, 5144), (583, 5144), (646, 5144), (772, 5144), (516, 5144), (2564, 5144), (575, 3072), (602, 7589)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 42 (extend g_0 4 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 3

private def g_s2 : Graph := extend g_s1 9 10

private def g_s3 : Graph := extend g_s2 11 9

private def g_s4 : Graph := extend g_s3 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 41 (extend g_s4 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 40 (extend g_s4 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 39 (extend g_s4 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 38 (extend g_s4 5 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4650) (b := 3541) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_1
  · exact good_sound (a := 599) (b := 5160) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 39 _ sub' cert_3
  · exact sound deg 2 38 _ sub' cert_4
  · exact good_sound (a := 4648) (b := 3159) sub' (by decide)
  · exact good_sound (a := 599) (b := 5160) sub' (by decide)
  · exact good_sound (a := 599) (b := 7208) sub' (by decide)
  · exact good_sound (a := 599) (b := 5160) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 519) (b := 1048) sub' (by decide)
  · exact good_sound (a := 518) (b := 1048) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 551) (b := 1048) sub' (by decide)
  · exact good_sound (a := 583) (b := 1048) sub' (by decide)
  · exact good_sound (a := 646) (b := 1048) sub' (by decide)
  · exact good_sound (a := 772) (b := 1048) sub' (by decide)
  · exact good_sound (a := 516) (b := 1048) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2564) (b := 1048) sub' (by decide)
  · exact good_sound (a := 4647) (b := 1048) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 536) (b := 3079) sub' (by decide)
  · exact good_sound (a := 536) (b := 3078) sub' (by decide)
  · exact good_sound (a := 536) (b := 3076) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 536) (b := 3111) sub' (by decide)
  · exact good_sound (a := 536) (b := 3143) sub' (by decide)
  · exact good_sound (a := 536) (b := 3206) sub' (by decide)
  · exact good_sound (a := 536) (b := 3334) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 540) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 536) (b := 7207) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 515) (b := 1048) sub' (by decide)
  · exact good_sound (a := 514) (b := 1048) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 594) (b := 5549) sub' (by decide)
  · exact good_sound (a := 547) (b := 1048) sub' (by decide)
  · exact good_sound (a := 578) (b := 5549) sub' (by decide)
  · exact good_sound (a := 642) (b := 1048) sub' (by decide)
  · exact good_sound (a := 770) (b := 1048) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 2642) (b := 5549) sub' (by decide)
  · exact good_sound (a := 4643) (b := 1048) sub' (by decide)

private def g_s5 : Graph := extend g_0 4 9

private def g_s6 : Graph := extend g_s5 11 9

private def g_s7 : Graph := extend g_s6 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 34 (extend g_s7 2 6) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 519) (b := 1144) sub' (by decide)
  · exact good_sound (a := 518) (b := 1144) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 532) (b := 5224) sub' (by decide)
  · exact good_sound (a := 551) (b := 1112) sub' (by decide)
  · exact sound deg 5 34 _ sub' cert_5
  · exact good_sound (a := 646) (b := 5224) sub' (by decide)
  · exact good_sound (a := 772) (b := 5224) sub' (by decide)
  · exact good_sound (a := 516) (b := 1144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2564) (b := 5224) sub' (by decide)
  · exact good_sound (a := 4647) (b := 1112) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 30 (extend g_s6 6 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s6 6 9

private def g_s9 : Graph := extend g_s8 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 29 (extend g_s9 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 28 (extend g_s9 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 27 (extend g_s9 12 8) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 12 10

private def g_s11 : Graph := extend g_s10 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 26 (extend g_s11 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 25 (extend g_s11 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 24 (extend g_s11 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 23 (extend g_s11 3 8) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 26 _ sub' cert_10
  · exact good_sound (a := 526) (b := 3505) sub' (by decide)
  · exact good_sound (a := 524) (b := 3505) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 25 _ sub' cert_11
  · exact good_sound (a := 588) (b := 3505) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_12
  · exact sound deg 2 23 _ sub' cert_13
  · exact good_sound (a := 524) (b := 3505) sub' (by decide)
  · exact good_sound (a := 4628) (b := 1032) sub' (by decide)
  · exact good_sound (a := 4628) (b := 3080) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 519) (b := 5128) sub' (by decide)
  · exact good_sound (a := 518) (b := 1465) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 532) (b := 5128) sub' (by decide)
  · exact good_sound (a := 551) (b := 5128) sub' (by decide)
  · exact good_sound (a := 580) (b := 5128) sub' (by decide)
  · exact good_sound (a := 646) (b := 5128) sub' (by decide)
  · exact good_sound (a := 772) (b := 5128) sub' (by decide)
  · exact good_sound (a := 516) (b := 1465) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2564) (b := 5128) sub' (by decide)
  · exact node_11 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 22 (extend g_s9 12 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 29 _ sub' cert_7
  · exact good_sound (a := 4622) (b := 3505) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4684) (b := 3505) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_8
  · exact sound deg 2 27 _ sub' cert_9
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact node_10 deg sub'
  · exact sound deg 2 22 _ sub' cert_14
  · exact absurd rfl hne

private def g_s12 : Graph := extend g_s8 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 21 (extend g_s12 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 19 (extend g_s12 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 18 (extend g_s12 12 11) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 21 _ sub' cert_15
  · exact good_sound (a := 4622) (b := 3569) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3569) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3569) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4680) (b := 3509) sub' (by decide)
  · exact good_sound (a := 5064) (b := 3127) sub' (by decide)
  · exact good_sound (a := 4936) (b := 3127) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3569) sub' (by decide)
  · exact sound deg 3 19 _ sub' cert_16
  · exact sound deg 2 18 _ sub' cert_17
  · exact absurd rfl hne

private def g_s13 : Graph := extend g_s8 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 29 (extend g_s13 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 28 (extend g_s13 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 27 (extend g_s13 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 16 (extend g_s13 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 15 (extend g_s13 12 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 29 _ sub' cert_18
  · exact good_sound (a := 4622) (b := 3505) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4684) (b := 3505) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_19
  · exact sound deg 2 27 _ sub' cert_20
  · exact good_sound (a := 4620) (b := 3505) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_21
  · exact sound deg 2 15 _ sub' cert_22
  · exact absurd rfl hne

private def g_s14 : Graph := extend g_s8 8 11

private def g_s15 : Graph := extend g_s14 9 10

private def g_s16 : Graph := extend g_s15 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 14 (extend g_s16 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 13 (extend g_s16 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 11 (extend g_s16 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 9 (extend g_s16 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 8 (extend g_s16 2 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 7 (extend g_s16 2 12) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 14 _ sub' cert_23
  · exact good_sound (a := 518) (b := 3513) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 532) (b := 7593) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_24
  · exact good_sound (a := 580) (b := 7593) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_25
  · exact sound deg 3 9 _ sub' cert_26
  · exact good_sound (a := 516) (b := 3513) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 8 _ sub' cert_27
  · exact sound deg 2 7 _ sub' cert_28

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 536) (b := 1031) sub' (by decide)
  · exact good_sound (a := 536) (b := 1030) sub' (by decide)
  · exact good_sound (a := 536) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7081) (b := 1110) sub' (by decide)
  · exact good_sound (a := 536) (b := 1063) sub' (by decide)
  · exact good_sound (a := 536) (b := 1095) sub' (by decide)
  · exact good_sound (a := 536) (b := 1158) sub' (by decide)
  · exact good_sound (a := 536) (b := 1286) sub' (by decide)
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 536) (b := 5159) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2945) (b := 5230) sub' (by decide)
  · exact good_sound (a := 514) (b := 1469) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 528) (b := 5167) sub' (by decide)
  · exact good_sound (a := 2977) (b := 1118) sub' (by decide)
  · exact good_sound (a := 576) (b := 5167) sub' (by decide)
  · exact good_sound (a := 2944) (b := 5167) sub' (by decide)
  · exact good_sound (a := 2816) (b := 5167) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'
  · exact good_sound (a := 2560) (b := 5167) sub' (by decide)
  · exact good_sound (a := 7073) (b := 1118) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)
  · exact node_13 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 5033) (b := 3158) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 4 (extend g_s6 6 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4651) (b := 3156) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 4655) (b := 3152) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 4651) (b := 3540) sub' (by decide)
  · exact good_sound (a := 4651) (b := 3412) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 4655) (b := 3152) sub' (by decide)
  · exact good_sound (a := 4655) (b := 3152) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_29

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 536) (b := 3079) sub' (by decide)
  · exact good_sound (a := 536) (b := 3078) sub' (by decide)
  · exact good_sound (a := 536) (b := 3076) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 536) (b := 3111) sub' (by decide)
  · exact good_sound (a := 536) (b := 3143) sub' (by decide)
  · exact good_sound (a := 536) (b := 3206) sub' (by decide)
  · exact good_sound (a := 536) (b := 3334) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 540) (b := 3072) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 536) (b := 7207) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 0 (extend g_0 4 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4714) (b := 3477) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_0
  · exact good_sound (a := 4651) (b := 3092) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4651) (b := 3476) sub' (by decide)
  · exact good_sound (a := 4651) (b := 3348) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 4655) (b := 3088) sub' (by decide)
  · exact good_sound (a := 4655) (b := 3088) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_30

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29203

theorem PEqualNP.Outside.L_lib_29203 :
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 6], [0, 6], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29203.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
