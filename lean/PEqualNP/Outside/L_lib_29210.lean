import Mathlib

namespace PEqualNP.Outside.L_lib_29210

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [0, 0, 66, 2, 68, 1, 0, 77, 78, 79, 80, 81, 68]), (12, [69, 70, 71, 71, 72, 0, 0, 73, 74, 75, 76, 71, 0]), (1, [32, 0, 0, 0, 23, 32, 23, 33, 34, 35, 36, 3, 23]), (3, [37, 67, 39, 0, 0, 40, 41, 42, 43, 44, 45, 0, 46]), (9, [52, 0, 0, 63, 52, 64, 52, 53, 52, 0, 7, 65, 52]), (9, [47, 0, 0, 63, 47, 64, 47, 47, 47, 0, 50, 65, 47]), (9, [52, 0, 0, 48, 52, 49, 52, 53, 52, 0, 7, 51, 52]), (11, [54, 25, 55, 55, 0, 0, 56, 57, 58, 59, 8, 0, 62]), (1, [21, 0, 0, 0, 23, 31, 23, 33, 34, 35, 36, 9, 23]), (3, [37, 38, 39, 0, 0, 40, 60, 42, 43, 44, 45, 0, 61]), (9, [47, 0, 0, 48, 47, 49, 47, 47, 47, 0, 50, 51, 47]), (1, [14, 0, 0, 0, 23, 13, 23, 33, 34, 35, 36, 12, 23]), (3, [37, 38, 39, 0, 0, 40, 41, 42, 43, 44, 45, 0, 46]), (11, [24, 25, 26, 26, 0, 0, 27, 28, 29, 30, 31, 0, 32]), (5, [0, 15, 16, 16, 17, 0, 0, 18, 19, 20, 21, 16, 22])]]

def leaves : List (List (Nat × Nat)) := [
  [(2094, 5969), (2092, 4307), (1030, 48), (2220, 4435), (2348, 4691), (2604, 4435), (3116, 4435), (1030, 4144), (2221, 4178), (2189, 114), (2062, 1969), (2060, 179), (2124, 307), (2188, 114), (2316, 114), (2572, 114), (3084, 114), (6220, 307), (2349, 4306), (2221, 4434), (2221, 4690), (2221, 5202), (141, 2162), (14, 1969), (12, 2227), (173, 6226), (76, 2227), (140, 2355), (268, 2227), (524, 2227), (1036, 2227), (4172, 2355)],
  [(2092, 5073), (1094, 825), (1094, 817), (2092, 6097), (1094, 2865), (3116, 4945), (3116, 5073), (2189, 1072), (2060, 1969), (2253, 1072), (2188, 1072), (2316, 1072), (2572, 1072), (205, 1072), (4301, 1072), (6349, 1072), (5190, 825), (5190, 817), (5190, 2865), (5188, 315), (14, 4144), (2221, 4176), (6285, 112), (6158, 112), (6156, 112), (2221, 4112), (6284, 112), (6412, 112), (6668, 112), (2221, 5136), (5316, 315), (5444, 571)],
  [(5700, 315), (2221, 5200), (7236, 315)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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

private def g_s1 : Graph := extend g_0 10 1

private def g_s2 : Graph := extend g_s1 9 10

private def g_s3 : Graph := extend g_s2 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 11 (extend g_s3 6 2) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 11 _ sub' cert_0
  · exact good_sound (a := 1030) (b := 4184) sub' (by decide)
  · exact good_sound (a := 2221) (b := 4176) sub' (by decide)
  · exact good_sound (a := 1030) (b := 112) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2349) (b := 5840) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5968) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5712) sub' (by decide)
  · exact good_sound (a := 2221) (b := 5200) sub' (by decide)
  · exact good_sound (a := 1030) (b := 6224) sub' (by decide)
  · exact good_sound (a := 2221) (b := 4176) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 122) sub' (by decide)
  · exact good_sound (a := 6) (b := 1969) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 165) (b := 4186) sub' (by decide)
  · exact good_sound (a := 70) (b := 1841) sub' (by decide)
  · exact good_sound (a := 132) (b := 4186) sub' (by decide)
  · exact good_sound (a := 260) (b := 4186) sub' (by decide)
  · exact good_sound (a := 516) (b := 4186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 4186) sub' (by decide)
  · exact good_sound (a := 4166) (b := 1841) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 4945) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1030) (b := 4953) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4945) sub' (by decide)
  · exact good_sound (a := 1030) (b := 817) sub' (by decide)
  · exact good_sound (a := 1030) (b := 881) sub' (by decide)
  · exact good_sound (a := 1030) (b := 5073) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4945) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 1030) (b := 6993) sub' (by decide)
  · exact good_sound (a := 1030) (b := 4945) sub' (by decide)

private def g_s4 : Graph := extend g_0 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 10 (extend g_s4 5 2) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 6 (extend g_s5 2 4) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 122) sub' (by decide)
  · exact good_sound (a := 6) (b := 1072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 6 _ sub' cert_2
  · exact good_sound (a := 165) (b := 4186) sub' (by decide)
  · exact good_sound (a := 197) (b := 1072) sub' (by decide)
  · exact good_sound (a := 132) (b := 4186) sub' (by decide)
  · exact good_sound (a := 260) (b := 4186) sub' (by decide)
  · exact good_sound (a := 516) (b := 4186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 4186) sub' (by decide)
  · exact good_sound (a := 4293) (b := 1072) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1221) (b := 58) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_1
  · exact good_sound (a := 1221) (b := 56) sub' (by decide)
  · exact good_sound (a := 1221) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1349) (b := 186) sub' (by decide)
  · exact good_sound (a := 1221) (b := 314) sub' (by decide)
  · exact good_sound (a := 1221) (b := 570) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1221) (b := 2096) sub' (by decide)
  · exact good_sound (a := 1221) (b := 4144) sub' (by decide)

private def g_s6 : Graph := extend g_0 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 5 (extend g_s6 5 2) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 5 10

private def g_s8 : Graph := extend g_s7 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 4 (extend g_s8 4 2) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5156) (b := 283) sub' (by decide)
  · exact good_sound (a := 5156) (b := 26) sub' (by decide)
  · exact sound deg 5 4 _ sub' cert_4
  · exact good_sound (a := 5156) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5156) (b := 90) sub' (by decide)
  · exact good_sound (a := 5156) (b := 154) sub' (by decide)
  · exact good_sound (a := 5156) (b := 282) sub' (by decide)
  · exact good_sound (a := 5156) (b := 538) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact good_sound (a := 5156) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 122) sub' (by decide)
  · exact good_sound (a := 6) (b := 1072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 165) (b := 4186) sub' (by decide)
  · exact good_sound (a := 197) (b := 1072) sub' (by decide)
  · exact good_sound (a := 132) (b := 4186) sub' (by decide)
  · exact good_sound (a := 260) (b := 4186) sub' (by decide)
  · exact good_sound (a := 516) (b := 4186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2213) (b := 4186) sub' (by decide)
  · exact good_sound (a := 4293) (b := 1072) sub' (by decide)

private def g_s9 : Graph := extend g_s6 5 12

private def g_s10 : Graph := extend g_s9 4 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 0 (extend g_s10 11 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2189) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2062) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2060) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2060) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2253) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2188) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2316) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2572) (b := 4144) sub' (by decide)
  · exact good_sound (a := 3084) (b := 4144) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 0 _ sub' cert_5

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5156) (b := 283) sub' (by decide)
  · exact good_sound (a := 5156) (b := 26) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 5156) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5156) (b := 90) sub' (by decide)
  · exact good_sound (a := 5156) (b := 154) sub' (by decide)
  · exact good_sound (a := 5156) (b := 282) sub' (by decide)
  · exact good_sound (a := 5156) (b := 538) sub' (by decide)
  · exact good_sound (a := 2221) (b := 1040) sub' (by decide)
  · exact good_sound (a := 5156) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 5317) (b := 58) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_3
  · exact good_sound (a := 5317) (b := 56) sub' (by decide)
  · exact good_sound (a := 5317) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5445) (b := 186) sub' (by decide)
  · exact good_sound (a := 5317) (b := 314) sub' (by decide)
  · exact good_sound (a := 5317) (b := 570) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 5317) (b := 2096) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1157) (b := 4186) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1028) (b := 4186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1189) (b := 4186) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 1156) (b := 4186) sub' (by decide)
  · exact good_sound (a := 1284) (b := 4186) sub' (by decide)
  · exact good_sound (a := 1540) (b := 4186) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3237) (b := 4186) sub' (by decide)
  · exact node_6 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29210

theorem PEqualNP.Outside.L_lib_29210 :
  let N : List (List ℕ) := [[7, 8, 9], [2, 3], [3, 10], [4, 11], [5, 12], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [3, 4], [4, 5], [5, 6]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29210.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
