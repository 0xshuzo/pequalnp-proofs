import Mathlib

namespace PEqualNP.Outside.L_lib_29169

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(5, [53, 54, 54, 54, 54, 0, 0, 55, 56, 57, 58, 54, 59, 0]), (5, [46, 47, 47, 47, 47, 0, 0, 48, 49, 50, 51, 47, 52, 0]), (13, [0, 32, 3, 32, 32, 32, 0, 41, 42, 43, 44, 32, 45, 0]), (9, [33, 0, 0, 34, 35, 36, 33, 33, 33, 0, 37, 38, 39, 40]), (12, [25, 26, 26, 26, 26, 0, 0, 27, 28, 29, 30, 26, 0, 31]), (2, [7, 8, 0, 0, 0, 9, 6, 18, 19, 20, 21, 22, 23, 24]), (12, [10, 11, 11, 12, 11, 0, 0, 13, 14, 15, 16, 11, 0, 17])]]

def leaves : List (List (Nat × Nat)) := [
  [(135, 2136), (6, 2136), (8359, 4184), (6295, 1128), (6166, 1128), (6170, 325), (6294, 1128), (6422, 1128), (6678, 1128), (7194, 325), (14487, 1128), (134, 1128), (262, 1128), (518, 1128), (9383, 4184), (10407, 4184), (12455, 2136), (8327, 1128), (6303, 96), (6174, 96), (6302, 96), (6430, 96), (6686, 96), (7198, 96), (14495, 96), (10298, 1477), (10302, 961), (10294, 969), (9262, 4945), (7198, 993), (10302, 1985), (12350, 3009)],
  [(10302, 5057), (7198, 9153), (10426, 1349), (10554, 1733), (10810, 1349), (9258, 4437), (14394, 1349), (2239, 9280), (2110, 9280), (2238, 9280), (2366, 9280), (2622, 9280), (1066, 4565), (6206, 9280), (2239, 8256), (2110, 8256), (2238, 8256), (2366, 8256), (2622, 8256), (3134, 8256), (6206, 8256)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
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
private theorem cert_0 : check 3 5 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 10

private def g_s2 : Graph := extend g_s1 3 6

private def g_s3 : Graph := extend g_s2 12 10

private def g_s4 : Graph := extend g_s3 1 6

private def g_s5 : Graph := extend g_s4 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 2 (extend g_s5 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 1 (extend g_s5 10 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 2 _ sub' cert_2
  · exact good_sound (a := 1034) (b := 4437) sub' (by decide)
  · exact good_sound (a := 10427) (b := 1092) sub' (by decide)
  · exact good_sound (a := 10423) (b := 1096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10431) (b := 1088) sub' (by decide)
  · exact good_sound (a := 1162) (b := 4437) sub' (by decide)
  · exact good_sound (a := 10427) (b := 1348) sub' (by decide)
  · exact good_sound (a := 10427) (b := 1604) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12479) (b := 3136) sub' (by decide)
  · exact good_sound (a := 10431) (b := 5184) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_3

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135) (b := 3152) sub' (by decide)
  · exact good_sound (a := 6) (b := 3152) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8359) (b := 5200) sub' (by decide)
  · exact good_sound (a := 7194) (b := 325) sub' (by decide)
  · exact good_sound (a := 134) (b := 1120) sub' (by decide)
  · exact good_sound (a := 262) (b := 1120) sub' (by decide)
  · exact good_sound (a := 518) (b := 1120) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 10407) (b := 5200) sub' (by decide)
  · exact good_sound (a := 12455) (b := 3152) sub' (by decide)
  · exact good_sound (a := 8327) (b := 1120) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 3152) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7186) (b := 333) sub' (by decide)
  · exact good_sound (a := 8355) (b := 5200) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 130) (b := 1120) sub' (by decide)
  · exact good_sound (a := 258) (b := 1120) sub' (by decide)
  · exact good_sound (a := 514) (b := 1120) sub' (by decide)
  · exact good_sound (a := 7186) (b := 333) sub' (by decide)
  · exact good_sound (a := 10403) (b := 5200) sub' (by decide)
  · exact good_sound (a := 12451) (b := 3152) sub' (by decide)
  · exact good_sound (a := 8323) (b := 1120) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6303) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6174) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6174) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6174) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6174) (b := 1120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6302) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6430) (b := 1120) sub' (by decide)
  · exact good_sound (a := 6686) (b := 1120) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 6174) (b := 1120) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14495) (b := 1120) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 3152) sub' (by decide)
  · exact good_sound (a := 14) (b := 3152) sub' (by decide)
  · exact good_sound (a := 14) (b := 3152) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8367) (b := 5200) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 142) (b := 1120) sub' (by decide)
  · exact good_sound (a := 270) (b := 1120) sub' (by decide)
  · exact good_sound (a := 526) (b := 1120) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10415) (b := 5200) sub' (by decide)
  · exact good_sound (a := 12463) (b := 3152) sub' (by decide)
  · exact good_sound (a := 8335) (b := 1120) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 0 (extend g_0 6 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9387) (b := 4180) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_0
  · exact good_sound (a := 9391) (b := 4176) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 9515) (b := 4820) sub' (by decide)
  · exact good_sound (a := 9387) (b := 4436) sub' (by decide)
  · exact good_sound (a := 9387) (b := 4692) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 12479) (b := 2112) sub' (by decide)
  · exact good_sound (a := 10431) (b := 4160) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29169

theorem PEqualNP.Outside.L_lib_29169 :
  let N : List (List ℕ) := [[7, 8], [2, 3], [3, 4], [4, 10], [11, 12], [6, 13], [0, 1], [1, 8, 9], [1, 2, 9], [1, 2], [4, 5], [5, 6, 12], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29169.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
