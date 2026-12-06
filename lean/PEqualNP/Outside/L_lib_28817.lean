import Mathlib

namespace PEqualNP.Outside.L_lib_28817

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 10 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 12).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 12) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 12) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 12 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 12 ∧ st.testBit v = true}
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
  a.testBit 4 && b.testBit 10 && closed g a && closed g b &&
    (List.range 12).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 12) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 12) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [0, 86, 0, 2, 1, 158, 159, 86, 86, 0, 86, 86]), (11, [0, 0, 147, 148, 149, 150, 151, 156, 157, 154, 155, 0]), (11, [0, 0, 147, 148, 149, 150, 151, 152, 153, 154, 155, 0]), (8, [0, 65, 136, 145, 146, 137, 138, 139, 0, 0, 140, 140]), (8, [0, 65, 136, 124, 68, 137, 138, 139, 0, 0, 140, 140]), (1, [141, 0, 0, 142, 143, 143, 144, 0, 103, 104, 55, 55]), (3, [33, 0, 7, 0, 0, 88, 89, 90, 57, 91, 33, 92]), (8, [0, 135, 136, 66, 135, 137, 138, 139, 0, 0, 140, 140]), (1, [129, 0, 0, 130, 131, 131, 132, 0, 133, 134, 55, 55]), (1, [105, 0, 0, 106, 107, 107, 108, 0, 10, 19, 55, 123]), (9, [0, 109, 0, 11, 109, 109, 117, 86, 109, 0, 86, 118]), (0, [0, 0, 77, 0, 77, 128, 111, 112, 113, 114, 115, 116]), (1, [93, 0, 0, 94, 13, 101, 102, 0, 103, 104, 55, 55]), (3, [38, 0, 95, 0, 0, 127, 97, 98, 60, 99, 38, 100]), (3, [33, 0, 15, 0, 0, 126, 89, 90, 57, 91, 33, 92]), (9, [0, 76, 0, 16, 76, 76, 85, 76, 76, 0, 86, 87]), (0, [0, 0, 77, 0, 77, 125, 79, 80, 81, 82, 83, 84]), (8, [0, 65, 68, 124, 68, 121, 122, 65, 0, 0, 65, 65]), (1, [105, 0, 0, 106, 107, 107, 108, 0, 20, 19, 55, 123]), (8, [0, 65, 119, 120, 119, 121, 122, 65, 0, 0, 65, 65]), (9, [0, 109, 0, 21, 109, 109, 117, 86, 109, 0, 86, 118]), (0, [0, 0, 77, 0, 77, 110, 111, 112, 113, 114, 115, 116]), (1, [93, 0, 0, 94, 23, 101, 102, 0, 103, 104, 55, 55]), (3, [38, 0, 95, 0, 0, 96, 97, 98, 60, 99, 38, 100]), (3, [33, 0, 25, 0, 0, 88, 89, 90, 57, 91, 33, 92]), (9, [0, 76, 0, 26, 76, 76, 85, 76, 76, 0, 86, 87]), (0, [0, 0, 77, 0, 77, 78, 79, 80, 81, 82, 83, 84]), (2, [0, 57, 0, 34, 35, 58, 59, 60, 28, 74, 0, 75]), (7, [61, 62, 0, 63, 62, 62, 64, 0, 0, 29, 72, 73]), (8, [0, 65, 66, 67, 68, 69, 70, 71, 0, 0, 67, 67]), (1, [42, 0, 0, 31, 51, 51, 52, 0, 53, 54, 55, 56]), (0, [0, 0, 43, 0, 43, 44, 45, 46, 47, 48, 49, 50])],
    [(2, [0, 33, 0, 34, 35, 36, 37, 38, 39, 40, 0, 41])]]

def leaves : List (List (Nat × Nat)) := [
  [(22, 1033), (28, 1411), (20, 1411), (54, 1033), (84, 1033), (148, 1033), (788, 1033), (532, 1033), (2070, 1033), (51, 3212), (21, 3082), (117, 3082), (58, 1089), (58, 1157), (58, 1281), (58, 1537), (58, 1025), (58, 3073), (50, 3212), (114, 3212), (307, 3212), (563, 3212), (29, 3074), (2098, 1165), (22, 1289), (54, 1289), (84, 1289), (148, 1289), (179, 3852), (178, 3852), (788, 3210), (242, 3852)],
  [(29, 3458), (691, 3340), (23, 3336), (276, 1667), (23, 3432), (23, 3400), (23, 3464), (29, 3202), (2226, 1289), (532, 1289), (2070, 1289), (946, 1037), (21, 3978), (22, 1121), (22, 1089), (22, 1409), (22, 1281), (22, 1537), (22, 1025), (22, 3073), (1010, 1037), (29, 3970), (2994, 1037), (22, 1129), (22, 1097), (22, 1417), (22, 1545), (22, 3081), (148, 1027), (148, 3082), (50, 1037), (148, 1129)],
  [(148, 1097), (50, 1165), (148, 1545), (148, 3081), (29, 3106), (29, 3138), (148, 1283), (148, 1539), (788, 1027), (788, 3082), (50, 1417), (114, 1417), (818, 1165), (788, 1121), (788, 1089), (826, 1157), (178, 1281), (178, 1537), (788, 1025), (788, 3073), (882, 1165), (2866, 1165), (276, 1539), (284, 1539), (29, 3490), (29, 3522), (2098, 1417), (284, 1667), (22, 1057), (22, 1065), (148, 1065), (788, 1057)],
  [(51, 3204), (58, 3204), (50, 3204), (114, 3204), (307, 3204), (563, 3204), (434, 1037), (691, 3332), (23, 3424), (23, 3392), (23, 3456), (23, 3328), (51, 3844), (58, 3844), (50, 3844), (114, 3844), (2332, 1667), (2324, 1667), (435, 3076), (2168, 1031), (2160, 1031), (23, 3168), (23, 3136), (3064, 1031), (2936, 1031), (435, 3588), (23, 3072), (3056, 1031), (2928, 1031), (29, 4002), (29, 4034)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 33 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (12, [])
      decide (v < 12 ∧ (g v).length < 3) && (List.range 12).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 33
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 12) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 12, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 12, w ≠ v → w ∉ g v →
      (∀ u < 12, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (12, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 6 10

private def g_s2 : Graph := extend g_s1 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 32 (extend g_s2 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 30 (extend g_s2 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 27 (extend g_s2 3 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 32 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 435) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23) (b := 3176) sub' (by decide)
  · exact good_sound (a := 23) (b := 3144) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_1
  · exact sound deg 4 27 _ sub' cert_2
  · exact good_sound (a := 435) (b := 3596) sub' (by decide)
  · exact good_sound (a := 23) (b := 3080) sub' (by decide)
  · exact good_sound (a := 23) (b := 3080) sub' (by decide)

private def g_s3 : Graph := extend g_s1 11 4

private def g_s4 : Graph := extend g_s3 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 24 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 22 (extend g_s4 2 7) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 8

private def g_s6 : Graph := extend g_s5 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 18 (extend g_s6 3 7) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 788) (b := 1033) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 178) (b := 1037) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 788) (b := 1129) sub' (by decide)
  · exact good_sound (a := 788) (b := 1097) sub' (by decide)
  · exact sound deg 4 18 _ sub' cert_5
  · exact good_sound (a := 178) (b := 1289) sub' (by decide)
  · exact good_sound (a := 178) (b := 1545) sub' (by decide)
  · exact good_sound (a := 788) (b := 1033) sub' (by decide)
  · exact good_sound (a := 788) (b := 3081) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 17 (extend g_s5 7 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 788) (b := 1155) sub' (by decide)
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 788) (b := 3210) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 29) (b := 3234) sub' (by decide)
  · exact good_sound (a := 29) (b := 3266) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 17 _ sub' cert_6
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 4 24 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 1411) sub' (by decide)
  · exact good_sound (a := 20) (b := 1411) sub' (by decide)
  · exact good_sound (a := 52) (b := 1411) sub' (by decide)
  · exact good_sound (a := 84) (b := 1411) sub' (by decide)
  · exact sound deg 3 22 _ sub' cert_4
  · exact node_5 deg sub'
  · exact good_sound (a := 532) (b := 1411) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2068) (b := 1411) sub' (by decide)

private def g_s7 : Graph := extend g_s3 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 14 (extend g_s7 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 12 (extend g_s7 2 7) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 2 8

private def g_s9 : Graph := extend g_s8 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 9 (extend g_s9 3 7) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 788) (b := 1033) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 178) (b := 1037) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 788) (b := 1065) sub' (by decide)
  · exact good_sound (a := 788) (b := 1097) sub' (by decide)
  · exact sound deg 4 9 _ sub' cert_9
  · exact good_sound (a := 178) (b := 1289) sub' (by decide)
  · exact good_sound (a := 178) (b := 1545) sub' (by decide)
  · exact good_sound (a := 788) (b := 1033) sub' (by decide)
  · exact good_sound (a := 788) (b := 3081) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 17 (extend g_s8 7 9) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 788) (b := 1155) sub' (by decide)
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 788) (b := 3210) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 29) (b := 3234) sub' (by decide)
  · exact good_sound (a := 29) (b := 3266) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 17 _ sub' cert_10
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 4 14 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 1411) sub' (by decide)
  · exact good_sound (a := 20) (b := 1411) sub' (by decide)
  · exact good_sound (a := 116) (b := 1411) sub' (by decide)
  · exact good_sound (a := 84) (b := 1411) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_8
  · exact node_8 deg sub'
  · exact good_sound (a := 532) (b := 1411) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2068) (b := 1411) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 57) (b := 3078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 56) (b := 3078) sub' (by decide)
  · exact good_sound (a := 48) (b := 3078) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 441) (b := 3078) sub' (by decide)
  · exact good_sound (a := 313) (b := 3078) sub' (by decide)
  · exact good_sound (a := 569) (b := 3078) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 2096) (b := 1031) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 8 (extend g_s1 11 7) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s1 11 8

private def g_s11 : Graph := extend g_s10 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 6 (extend g_s11 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 5 (extend g_s11 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 4 (extend g_s11 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 3 (extend g_s11 2 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 6 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 28) (b := 1411) sub' (by decide)
  · exact good_sound (a := 20) (b := 1411) sub' (by decide)
  · exact good_sound (a := 116) (b := 1411) sub' (by decide)
  · exact good_sound (a := 84) (b := 1411) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_13
  · exact sound deg 2 4 _ sub' cert_14
  · exact good_sound (a := 532) (b := 1411) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 3 _ sub' cert_15

private theorem node_10 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 179) (b := 3844) sub' (by decide)
  · exact good_sound (a := 178) (b := 3844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 186) (b := 3844) sub' (by decide)
  · exact good_sound (a := 178) (b := 3844) sub' (by decide)
  · exact good_sound (a := 178) (b := 3844) sub' (by decide)
  · exact good_sound (a := 242) (b := 3844) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)
  · exact good_sound (a := 29) (b := 3202) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 435) (b := 3076) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 23) (b := 3168) sub' (by decide)
  · exact good_sound (a := 23) (b := 3136) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_11
  · exact node_10 deg sub'
  · exact good_sound (a := 435) (b := 3588) sub' (by decide)
  · exact good_sound (a := 23) (b := 3072) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 0 (extend g_0 6 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 121) (b := 3078) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 120) (b := 3078) sub' (by decide)
  · exact good_sound (a := 112) (b := 3078) sub' (by decide)
  · exact good_sound (a := 112) (b := 3078) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 505) (b := 3078) sub' (by decide)
  · exact good_sound (a := 377) (b := 3078) sub' (by decide)
  · exact good_sound (a := 633) (b := 3078) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 3 0 _ sub' cert_16

end PEqualNP.Outside.L_lib_28817

theorem PEqualNP.Outside.L_lib_28817 :
  let N : List (List ℕ) := [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [0, 1]]
  ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28817.node_0 (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
