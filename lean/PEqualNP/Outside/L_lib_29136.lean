import Mathlib

namespace PEqualNP.Outside.L_lib_29136

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [6, 14], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(10, [102, 103, 103, 0, 104, 102, 105, 102, 102, 106, 0, 0, 1, 102, 102]), (12, [107, 108, 14, 0, 0, 107, 109, 107, 107, 107, 110, 107, 0, 107, 107]), (2, [95, 96, 0, 0, 97, 95, 98, 95, 95, 99, 0, 100, 101, 95, 95]), (14, [0, 80, 80, 58, 59, 60, 0, 5, 4, 92, 93, 94, 79, 60, 0]), (7, [48, 0, 87, 50, 70, 48, 88, 0, 0, 89, 90, 91, 75, 48, 48]), (0, [0, 0, 81, 39, 62, 41, 82, 0, 83, 84, 85, 86, 68, 41, 41]), (14, [0, 57, 57, 58, 59, 60, 0, 8, 7, 76, 77, 78, 79, 60, 0]), (7, [48, 0, 69, 50, 70, 48, 71, 0, 0, 72, 73, 74, 75, 48, 48]), (0, [0, 0, 61, 39, 62, 41, 63, 0, 64, 65, 66, 67, 68, 41, 41]), (7, [48, 0, 49, 50, 51, 48, 52, 0, 0, 53, 54, 55, 56, 48, 48]), (0, [0, 0, 38, 39, 40, 41, 42, 0, 43, 44, 45, 46, 47, 41, 41]), (6, [0, 0, 18, 12, 28, 29, 0, 30, 31, 32, 33, 34, 35, 36, 37]), (4, [19, 20, 20, 21, 0, 0, 0, 22, 23, 24, 20, 20, 25, 26, 27]), (12, [14, 15, 14, 0, 0, 14, 16, 14, 14, 17, 14, 14, 0, 14, 14])]]

def leaves : List (List (Nat × Nat)) := [
  [(90, 32165), (7174, 25521), (7238, 25521), (90, 32677), (11, 3188), (3095, 104), (3094, 104), (30, 993), (3222, 104), (3350, 104), (3606, 104), (7190, 104), (27671, 104), (19479, 104), (15, 112), (15, 96), (15, 992), (15, 864), (15, 608), (15, 3184), (15, 2160), (15, 4192), (15, 8288), (15, 16480), (138, 27701), (3158, 24617), (142, 24625), (94, 24609), (142, 97), (138, 27957), (138, 28213), (142, 27697)],
  [(142, 26673), (142, 28721), (94, 24737), (778, 27829), (3158, 24745), (270, 24753), (270, 225), (270, 737), (270, 27825), (270, 26801), (270, 28849), (24590, 993), (3158, 24616), (7238, 24624), (94, 24608), (24714, 3189), (7238, 24625), (24718, 97), (24718, 865), (24718, 609), (24718, 3185), (24718, 2161), (3158, 28713), (25354, 3317), (7238, 24753), (24846, 225), (24846, 737), (24846, 3313), (24846, 2289), (3158, 28841), (25098, 3573), (25614, 993)],
  [(30734, 993), (3158, 28712), (16398, 993), (16522, 3189), (16526, 97), (16526, 865), (16526, 609), (16526, 3185), (16526, 2161), (17162, 3317), (16654, 225), (16654, 737), (16654, 3313), (16654, 2289), (16906, 3573), (17422, 993), (22542, 993), (90, 24997), (6, 2025), (86, 26537), (70, 28593), (90, 25509), (2134, 26537), (4182, 26537), (90, 26021), (1030, 27569), (1110, 31657), (1094, 27569), (90, 26533), (94, 31649), (5126, 27569), (5190, 27569)],
  [(94, 32673)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 14 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 14
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 2 13 (extend g_0 9 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 9 6

private def g_s2 : Graph := extend g_s1 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 11 (extend g_s2 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 10 (extend g_s2 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 9 (extend g_s2 3 8) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 3 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 6 (extend g_s3 5 1) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8266) (b := 3509) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_4
  · exact good_sound (a := 8266) (b := 3124) sub' (by decide)
  · exact good_sound (a := 3158) (b := 40) sub' (by decide)
  · exact good_sound (a := 8270) (b := 48) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8266) (b := 3508) sub' (by decide)
  · exact good_sound (a := 8266) (b := 3380) sub' (by decide)
  · exact good_sound (a := 8266) (b := 3636) sub' (by decide)
  · exact good_sound (a := 8270) (b := 3120) sub' (by decide)
  · exact good_sound (a := 8270) (b := 2096) sub' (by decide)
  · exact good_sound (a := 8270) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8266) (b := 19893) sub' (by decide)

private def g_s4 : Graph := extend g_s2 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 3 (extend g_s4 13 1) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16458) (b := 11701) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_5
  · exact good_sound (a := 16395) (b := 11316) sub' (by decide)
  · exact good_sound (a := 3158) (b := 8232) sub' (by decide)
  · exact good_sound (a := 16399) (b := 8240) sub' (by decide)
  · exact good_sound (a := 94) (b := 8224) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 16395) (b := 11700) sub' (by decide)
  · exact good_sound (a := 16395) (b := 11572) sub' (by decide)
  · exact good_sound (a := 16395) (b := 11828) sub' (by decide)
  · exact good_sound (a := 16399) (b := 11312) sub' (by decide)
  · exact good_sound (a := 16399) (b := 10288) sub' (by decide)
  · exact good_sound (a := 16399) (b := 12336) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 11 _ sub' cert_1
  · exact good_sound (a := 14) (b := 993) sub' (by decide)
  · exact good_sound (a := 14) (b := 993) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 74) (b := 28085) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_2
  · exact sound deg 2 9 _ sub' cert_3
  · exact good_sound (a := 522) (b := 28085) sub' (by decide)
  · exact good_sound (a := 1038) (b := 993) sub' (by decide)
  · exact good_sound (a := 6158) (b := 993) sub' (by decide)
  · exact good_sound (a := 4106) (b := 28085) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_4 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 7174) (b := 993) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 90) (b := 32677) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)
  · exact good_sound (a := 90) (b := 32165) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 2 (extend g_0 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 0 (extend g_0 9 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3158) (b := 25513) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_0
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 2 _ sub' cert_6
  · exact sound deg 3 0 _ sub' cert_7
  · exact good_sound (a := 3158) (b := 29609) sub' (by decide)
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)
  · exact good_sound (a := 94) (b := 25505) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29136

theorem PEqualNP.Outside.L_lib_29136 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [6, 14], [0, 6]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29136.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
