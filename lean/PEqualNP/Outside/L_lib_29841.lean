import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29841

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 6 ∧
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
  a.testBit 4 && b.testBit 6 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [23, 1, 24, 4, 0, 0, 0, 25, 26, 5, 27, 22, 28]), (8, [29, 0, 0, 30, 2, 31, 29, 29, 0, 32, 3, 33, 34]), (10, [35, 36, 35, 0, 0, 37, 35, 35, 35, 36, 0, 38, 39]), (2, [40, 41, 0, 0, 41, 42, 40, 43, 40, 44, 0, 45, 46]), (10, [47, 47, 47, 0, 0, 48, 47, 47, 47, 47, 0, 49, 50]), (10, [51, 51, 51, 0, 0, 52, 51, 51, 51, 6, 0, 53, 54]), (1, [55, 0, 0, 56, 7, 57, 58, 59, 60, 0, 21, 61, 62]), (6, [0, 0, 63, 64, 8, 65, 0, 66, 67, 63, 63, 68, 69]), (2, [70, 70, 0, 0, 9, 71, 70, 70, 70, 15, 0, 72, 73]), (8, [36, 0, 0, 74, 36, 36, 75, 76, 0, 10, 77, 78, 36]), (9, [79, 80, 0, 0, 81, 11, 80, 82, 83, 0, 84, 14, 85]), (11, [12, 86, 87, 86, 0, 0, 86, 88, 89, 86, 90, 0, 13]), (12, [0, 91, 92, 93, 94, 94, 0, 95, 96, 97, 98, 99, 0]), (5, [100, 101, 102, 103, 104, 0, 0, 105, 106, 107, 108, 109, 0]), (3, [110, 111, 112, 0, 0, 113, 111, 114, 115, 111, 116, 0, 117]), (8, [36, 0, 0, 74, 36, 36, 75, 76, 0, 16, 118, 78, 36]), (9, [79, 119, 0, 0, 81, 17, 119, 120, 121, 0, 122, 20, 85]), (11, [18, 123, 87, 123, 0, 0, 123, 124, 125, 123, 87, 0, 19]), (12, [0, 91, 126, 93, 94, 94, 0, 95, 96, 97, 98, 99, 0]), (5, [127, 101, 128, 103, 104, 0, 0, 105, 106, 107, 108, 109, 0]), (3, [110, 129, 112, 0, 0, 113, 129, 130, 131, 129, 112, 0, 117]), (2, [70, 70, 0, 0, 132, 71, 70, 70, 70, 132, 0, 72, 73]), (3, [133, 133, 133, 0, 0, 134, 133, 133, 133, 133, 133, 0, 135])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1173, 6762), (1044, 7147), (1172, 7019), (1300, 6891), (1040, 7151), (5269, 2666), (30, 449), (1046, 6633), (30, 4577), (1046, 7145), (30, 6625), (30, 4545), (538, 1477), (4401, 1606), (538, 5605), (538, 7653), (538, 5573), (538, 453), (22, 7657), (538, 4581), (150, 7529), (534, 7657), (538, 6629), (538, 4549), (24, 1991), (24, 6119), (24, 8167), (24, 6087), (536, 1479), (536, 5607), (536, 7655), (536, 5575)]
private def lf_1 : List (Nat × Nat) := [(536, 451), (1556, 6635), (536, 4579), (4285, 66), (4413, 194), (4285, 322), (536, 6627), (536, 4547), (4275, 1604), (1556, 6248), (536, 4192), (4403, 1732), (4275, 1860), (536, 6240), (536, 4160), (536, 455), (536, 4583), (536, 6631), (536, 4551), (4537, 1606), (532, 449), (4529, 1606), (532, 7657), (6577, 1606), (785, 7278), (4277, 578), (528, 7663), (4405, 706), (4277, 834), (4277, 1602), (4881, 3182), (4277, 2634)]
private def lf_2 : List (Nat × Nat) := [(5041, 3150), (4405, 2762), (4277, 2890), (4277, 3658), (4146, 4045), (4148, 3019), (4152, 1991), (4144, 4047), (4274, 3917), (4402, 3789), (4656, 3535), (5168, 3023), (6192, 1991), (181, 6730), (50, 8141), (52, 7115), (56, 1991), (48, 8143), (178, 8013), (306, 7885), (560, 7631), (1072, 7119), (2096, 1991), (2576, 1487), (4277, 586), (7089, 1102), (2576, 5615), (4405, 714), (4277, 842), (4277, 1610), (2576, 5583), (5553, 582)]
private def lf_3 : List (Nat × Nat) := [(4285, 578), (4413, 706), (4285, 834), (4285, 1602), (5301, 2634), (4913, 3278), (5301, 2890), (5172, 3019), (1205, 6730), (1076, 7115), (5301, 586), (5429, 714), (5301, 842), (532, 7659), (2064, 1999), (2064, 6127), (2064, 6095)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 23 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 23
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
private theorem cert_0 : check 3 1 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 4 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 9

private def g_s2 : Graph := extend g_s1 10 9

private def g_s3 : Graph := extend g_s2 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s3 6 4) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4275) (b := 1604) sub' (by decide)
  · exact good_sound (a := 1556) (b := 6248) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2
  · exact good_sound (a := 536) (b := 4192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4403) (b := 1732) sub' (by decide)
  · exact good_sound (a := 4275) (b := 1860) sub' (by decide)
  · exact good_sound (a := 4275) (b := 1604) sub' (by decide)
  · exact good_sound (a := 4275) (b := 1604) sub' (by decide)
  · exact good_sound (a := 536) (b := 6240) sub' (by decide)
  · exact good_sound (a := 536) (b := 4160) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 21 (extend g_s2 1 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 536) (b := 451) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1556) (b := 6635) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 536) (b := 4579) sub' (by decide)
  · exact good_sound (a := 4285) (b := 66) sub' (by decide)
  · exact good_sound (a := 4413) (b := 194) sub' (by decide)
  · exact good_sound (a := 4285) (b := 322) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 21 _ sub' cert_3
  · exact good_sound (a := 536) (b := 6627) sub' (by decide)
  · exact good_sound (a := 536) (b := 4547) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 536) (b := 5607) sub' (by decide)
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact good_sound (a := 536) (b := 1479) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 536) (b := 7655) sub' (by decide)
  · exact good_sound (a := 536) (b := 5575) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 22 (extend g_0 4 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1173) (b := 6762) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 1044) (b := 7147) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1172) (b := 7019) sub' (by decide)
  · exact good_sound (a := 1300) (b := 6891) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1040) (b := 7151) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_4
  · exact good_sound (a := 5269) (b := 2666) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29841

theorem PEqualNP.Outside.L_lib_29841 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29841.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
