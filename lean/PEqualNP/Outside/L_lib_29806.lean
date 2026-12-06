import Mathlib

namespace PEqualNP.Outside.L_lib_29806

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 4], [4, 5], [5, 10], [11, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [5, 6], [0, 6, 12], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(13, [0, 0, 78, 1, 37, 83, 37, 84, 85, 86, 37, 42, 43, 0]), (1, [79, 0, 0, 0, 55, 2, 55, 63, 64, 65, 55, 66, 67, 55]), (3, [56, 80, 46, 0, 0, 0, 81, 57, 58, 59, 60, 61, 62, 82]), (6, [0, 68, 69, 70, 71, 72, 0, 73, 74, 75, 71, 76, 77, 0]), (1, [6, 0, 0, 0, 55, 5, 55, 63, 64, 65, 55, 66, 67, 55]), (3, [56, 45, 46, 0, 0, 0, 47, 57, 58, 59, 60, 61, 62, 54]), (3, [44, 45, 46, 0, 0, 0, 47, 48, 49, 50, 51, 52, 53, 54]), (13, [0, 0, 35, 36, 37, 38, 37, 39, 40, 41, 37, 42, 43, 0]), (9, [19, 0, 0, 33, 19, 34, 19, 22, 19, 0, 19, 23, 34, 24]), (12, [0, 18, 10, 25, 26, 26, 0, 27, 28, 29, 30, 31, 0, 32]), (9, [19, 0, 0, 20, 19, 21, 19, 22, 19, 0, 19, 23, 21, 24]), (9, [12, 0, 0, 13, 12, 12, 14, 12, 12, 0, 15, 12, 16, 17])]]

def leaves : List (List (Nat × Nat)) := [
  [(6, 2993), (6, 3001), (6, 3057), (6, 4017), (6, 7089), (6, 11185), (197, 4154), (6188, 1873), (8262, 4921), (8262, 4913), (6188, 2001), (4140, 3921), (6188, 10065), (197, 4152), (197, 4144), (325, 4282), (197, 4410), (197, 4666), (197, 5168), (197, 6192), (197, 12346), (9286, 4921), (9286, 4913), (9284, 4411), (1030, 12408), (2221, 9296), (1030, 12400), (9412, 4411), (9540, 4283), (9796, 4411), (4269, 11344), (2221, 13392)],
  [(141, 7216), (14, 7216), (12, 2227), (205, 5168), (140, 5168), (268, 5168), (524, 5168), (1036, 4403), (2189, 5168), (5132, 2355), (8333, 5168), (2221, 9298), (141, 10354), (140, 12402), (268, 12402), (524, 12402), (1036, 12402), (2189, 12402), (4237, 10354), (2349, 9426), (2221, 9554), (2221, 9810), (4269, 11346), (2221, 13394), (9349, 4218), (1092, 4411), (9349, 4216), (2221, 1104), (9349, 4208), (1220, 4411), (9349, 4474), (9349, 4730)],
  [(4269, 3152), (2221, 5200), (8196, 1371), (14380, 1363), (14, 11185), (76, 12338), (8204, 4403), (14372, 1371), (8324, 1371), (2221, 10064), (2221, 9808)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 11 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 9 (extend g_0 2 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 8 (extend g_s1 12 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 10

private def g_s3 : Graph := extend g_s2 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 7 (extend g_s3 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 4 (extend g_s3 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 3 (extend g_s3 10 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 12410) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_3
  · exact good_sound (a := 1028) (b := 12410) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_4
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1156) (b := 12410) sub' (by decide)
  · exact good_sound (a := 1284) (b := 12410) sub' (by decide)
  · exact good_sound (a := 1540) (b := 12410) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3205) (b := 12410) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5136) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_5

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7204) (b := 283) sub' (by decide)
  · exact good_sound (a := 3237) (b := 26) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 3237) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3237) (b := 8282) sub' (by decide)
  · exact good_sound (a := 3365) (b := 154) sub' (by decide)
  · exact good_sound (a := 3237) (b := 282) sub' (by decide)
  · exact good_sound (a := 3237) (b := 538) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5156) (b := 10330) sub' (by decide)
  · exact good_sound (a := 3237) (b := 12378) sub' (by decide)
  · exact good_sound (a := 3237) (b := 8218) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1221) (b := 4154) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_2
  · exact good_sound (a := 1221) (b := 4152) sub' (by decide)
  · exact good_sound (a := 1221) (b := 4144) sub' (by decide)
  · exact good_sound (a := 1221) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1349) (b := 4282) sub' (by decide)
  · exact good_sound (a := 1221) (b := 4410) sub' (by decide)
  · exact good_sound (a := 1221) (b := 4666) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1221) (b := 6192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1221) (b := 12346) sub' (by decide)

private def g_s4 : Graph := extend g_0 2 13

private def g_s5 : Graph := extend g_s4 6 2

private def g_s6 : Graph := extend g_s5 9 13

private def g_s7 : Graph := extend g_s6 10 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 0 (extend g_s7 12 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 4154) sub' (by decide)
  · exact good_sound (a := 6188) (b := 10065) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4152) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4144) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6316) (b := 10065) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4410) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4666) sub' (by decide)
  · exact good_sound (a := 8325) (b := 5168) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6192) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 0 _ sub' cert_6

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2156) (b := 10001) sub' (by decide)
  · exact good_sound (a := 8325) (b := 1050) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8325) (b := 1048) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8453) (b := 1178) sub' (by decide)
  · exact good_sound (a := 8325) (b := 1306) sub' (by decide)
  · exact good_sound (a := 8325) (b := 1562) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4204) (b := 12049) sub' (by decide)
  · exact good_sound (a := 2156) (b := 14097) sub' (by decide)
  · exact good_sound (a := 2156) (b := 10001) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8198) (b := 1873) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 1881) sub' (by decide)
  · exact good_sound (a := 8198) (b := 1873) sub' (by decide)
  · exact good_sound (a := 8198) (b := 4913) sub' (by decide)
  · exact good_sound (a := 8198) (b := 1873) sub' (by decide)
  · exact good_sound (a := 8198) (b := 2001) sub' (by decide)
  · exact good_sound (a := 8198) (b := 1873) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8198) (b := 1873) sub' (by decide)
  · exact good_sound (a := 8198) (b := 3921) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5969) sub' (by decide)
  · exact node_6 deg sub'

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 1114) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 8325) (b := 1112) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1104) sub' (by decide)
  · exact good_sound (a := 8325) (b := 4208) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8453) (b := 1242) sub' (by decide)
  · exact good_sound (a := 8325) (b := 1370) sub' (by decide)
  · exact good_sound (a := 8325) (b := 1626) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1104) sub' (by decide)
  · exact good_sound (a := 4269) (b := 3152) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5200) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 10362) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 9306) sub' (by decide)
  · exact sound deg 3 9 _ sub' cert_1
  · exact good_sound (a := 132) (b := 9306) sub' (by decide)
  · exact good_sound (a := 260) (b := 9306) sub' (by decide)
  · exact good_sound (a := 516) (b := 9306) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2181) (b := 9306) sub' (by decide)
  · exact good_sound (a := 4229) (b := 9306) sub' (by decide)
  · exact node_4 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29806

theorem PEqualNP.Outside.L_lib_29806 :
  let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 5], [5, 10], [11, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [5, 6], [0, 6, 12], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29806.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
