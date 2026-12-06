import Mathlib

namespace PEqualNP.Outside.L_lib_29091

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [139, 140, 0, 141, 140, 142, 140, 143, 46, 0, 0, 140, 140]), (1, [133, 0, 0, 134, 135, 136, 135, 137, 39, 0, 138, 135, 135]), (8, [71, 0, 0, 109, 3, 71, 131, 71, 0, 117, 118, 71, 132]), (2, [73, 119, 0, 0, 0, 73, 5, 73, 73, 125, 126, 73, 4]), (4, [127, 87, 114, 89, 0, 0, 90, 128, 115, 129, 130, 116, 0]), (12, [120, 121, 110, 111, 112, 0, 0, 122, 113, 123, 124, 112, 0]), (8, [71, 0, 0, 109, 7, 71, 96, 71, 0, 117, 118, 71, 99]), (2, [73, 74, 0, 0, 0, 73, 9, 73, 73, 84, 85, 73, 8]), (4, [86, 87, 114, 89, 0, 0, 90, 91, 115, 93, 94, 116, 0]), (12, [75, 76, 110, 111, 112, 0, 0, 80, 113, 82, 83, 112, 0]), (9, [105, 106, 0, 107, 106, 108, 106, 45, 46, 0, 0, 106, 106]), (1, [100, 0, 0, 101, 102, 103, 102, 38, 39, 0, 104, 102, 102]), (8, [71, 0, 0, 72, 13, 71, 96, 71, 0, 97, 98, 71, 99]), (2, [73, 74, 0, 0, 0, 73, 15, 73, 73, 84, 85, 73, 14]), (4, [86, 87, 88, 89, 0, 0, 90, 91, 92, 93, 94, 95, 0]), (12, [75, 76, 77, 78, 79, 0, 0, 80, 81, 82, 83, 79, 0]), (10, [68, 69, 0, 0, 69, 70, 69, 29, 30, 69, 0, 69, 69]), (9, [42, 66, 0, 67, 66, 42, 66, 45, 46, 0, 0, 66, 66]), (1, [37, 0, 0, 37, 64, 37, 64, 38, 39, 0, 65, 64, 64]), (12, [55, 56, 57, 58, 59, 0, 0, 60, 61, 62, 63, 59, 0]), (10, [27, 54, 0, 0, 54, 27, 54, 29, 30, 54, 0, 54, 54]), (10, [49, 49, 0, 0, 49, 49, 50, 51, 52, 49, 0, 49, 53]), (6, [0, 0, 26, 25, 32, 32, 0, 33, 34, 24, 23, 32, 48]), (9, [42, 43, 0, 44, 43, 43, 43, 45, 46, 0, 0, 43, 47]), (1, [35, 0, 0, 35, 36, 37, 36, 38, 39, 0, 40, 36, 41]), (10, [27, 28, 0, 0, 28, 28, 28, 29, 30, 28, 0, 28, 31])]]

def leaves : List (List (Nat × Nat)) := [
  [(1547, 2164), (4184, 3619), (397, 3698), (4184, 3747), (4184, 3875), (397, 7794), (15, 2160), (1547, 2548), (1547, 2420), (11, 2676), (397, 2162), (43, 6740), (4700, 2211), (4700, 2339), (1035, 2676), (397, 6258), (5208, 2595), (397, 2674), (523, 3188), (5208, 2723), (5208, 2851), (397, 6770), (15, 6256), (12, 3635), (12, 3699), (12, 3763), (12, 3891), (12, 7731), (429, 7762), (4127, 2144), (4126, 2144), (4124, 2144)],
  [(4120, 2144), (47, 6160), (4254, 2144), (4382, 2144), (4636, 2144), (5144, 2144), (429, 6226), (1067, 6740), (429, 6738), (555, 7252), (396, 7763), (396, 7762), (396, 3698), (4190, 2465), (392, 6230), (5722, 2469), (4568, 2087), (5659, 2532), (5658, 2532), (1674, 6164), (4120, 2532), (142, 6160), (4504, 2150), (142, 6416), (5656, 2532), (5144, 2532), (4568, 2599), (4568, 3111), (1563, 6628), (1562, 6565), (1674, 2068), (24, 6183)],
  [(1626, 6565), (408, 6246), (142, 2320), (1560, 6628), (1048, 6628), (142, 2064), (456, 2103), (1928, 6230), (1416, 6230), (4552, 2103), (139, 6740), (138, 6740), (396, 6226), (171, 6740), (1162, 6740), (396, 6739), (396, 6738), (650, 7252), (396, 2674), (264, 6230), (4124, 3875), (4120, 3875), (270, 6160), (4376, 2150), (28, 3875), (280, 6246), (270, 2064), (4190, 4001), (4190, 3489), (4440, 2087), (5659, 2404), (5658, 2404)],
  [(5786, 2404), (5656, 2404), (5144, 2404), (4440, 2599), (4440, 3111), (1563, 6500), (1690, 6500), (1560, 6500), (1048, 6500), (328, 2103), (4424, 2103), (267, 6740), (266, 6740), (268, 6226), (299, 6740), (268, 6355), (4700, 3363), (268, 6739), (268, 6738), (778, 7252), (268, 2674), (268, 6867)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 26 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 26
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
private theorem cert_0 : check 3 22 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 21 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s1 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 19 (extend g_s1 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 18 (extend g_s1 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 17 (extend g_s1 6 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1579) (b := 6228) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 47) (b := 6224) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_3
  · exact absurd rfl hne
  · exact good_sound (a := 1579) (b := 6612) sub' (by decide)
  · exact good_sound (a := 1579) (b := 6484) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_4
  · exact sound deg 2 17 _ sub' cert_5
  · exact good_sound (a := 47) (b := 6224) sub' (by decide)
  · exact good_sound (a := 47) (b := 6224) sub' (by decide)

private def g_s2 : Graph := extend g_0 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 16 (extend g_s2 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 12 (extend g_s2 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 11 (extend g_s2 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 10 (extend g_s2 6 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1674) (b := 6228) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_6
  · exact good_sound (a := 142) (b := 6224) sub' (by decide)
  · exact good_sound (a := 142) (b := 2160) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 12 _ sub' cert_7
  · exact good_sound (a := 1674) (b := 6484) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_8
  · exact sound deg 2 10 _ sub' cert_9
  · exact good_sound (a := 142) (b := 6224) sub' (by decide)
  · exact good_sound (a := 142) (b := 6224) sub' (by decide)

private def g_s3 : Graph := extend g_0 3 8

private def g_s4 : Graph := extend g_s3 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 6 (extend g_s4 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 2 (extend g_s4 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 1 (extend g_s4 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 0 (extend g_s4 6 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4188) (b := 3875) sub' (by decide)
  · exact good_sound (a := 4184) (b := 3875) sub' (by decide)
  · exact good_sound (a := 270) (b := 6224) sub' (by decide)
  · exact good_sound (a := 270) (b := 2160) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 6 _ sub' cert_10
  · exact sound deg 4 2 _ sub' cert_11
  · exact sound deg 2 1 _ sub' cert_12
  · exact sound deg 2 0 _ sub' cert_13
  · exact good_sound (a := 270) (b := 6224) sub' (by decide)
  · exact good_sound (a := 270) (b := 6224) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 268) (b := 3635) sub' (by decide)
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)
  · exact good_sound (a := 268) (b := 3698) sub' (by decide)
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)
  · exact good_sound (a := 268) (b := 3763) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)
  · exact good_sound (a := 268) (b := 7762) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 22 _ sub' cert_0
  · exact good_sound (a := 1546) (b := 2485) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 1610) (b := 2485) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 1544) (b := 6613) sub' (by decide)
  · exact good_sound (a := 1032) (b := 6613) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5706) (b := 2485) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29091

theorem PEqualNP.Outside.L_lib_29091 :
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 12], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [5, 6]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29091.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
