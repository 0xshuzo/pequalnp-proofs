import Mathlib

namespace PEqualNP.Outside.L_lib_29178

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 1, 13], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 13 ∧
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
  a.testBit 6 && b.testBit 13 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [65, 0, 0, 58, 66, 67, 68, 69, 65, 0, 63, 1, 68, 65]), (2, [70, 35, 0, 0, 36, 37, 35, 38, 34, 40, 71, 0, 35, 34]), (9, [57, 0, 0, 58, 59, 60, 61, 62, 57, 0, 63, 64, 61, 57]), (4, [17, 18, 17, 19, 0, 0, 0, 20, 17, 21, 22, 17, 4, 17]), (5, [0, 42, 42, 43, 42, 0, 0, 44, 45, 46, 47, 42, 5, 42]), (6, [48, 49, 50, 51, 27, 28, 0, 52, 53, 54, 55, 56, 0, 0]), (2, [34, 35, 0, 0, 36, 37, 35, 38, 39, 40, 41, 0, 35, 34]), (4, [17, 18, 17, 19, 0, 0, 0, 20, 17, 21, 22, 17, 8, 17]), (6, [23, 24, 25, 26, 27, 28, 0, 29, 30, 31, 32, 33, 0, 0]), (11, [10, 11, 11, 0, 0, 12, 11, 13, 14, 15, 16, 0, 11, 10])]]

def leaves : List (List (Nat × Nat)) := [
  [(5210, 10501), (6214, 9009), (5210, 10533), (6342, 9009), (6470, 8753), (5210, 11013), (7238, 9009), (5226, 10517), (5057, 10262), (5057, 9242), (5226, 10389), (5226, 11029), (5057, 11286), (961, 14358), (1130, 14613), (92, 9475), (88, 9475), (80, 8335), (96, 8335), (960, 14358), (832, 14358), (576, 8335), (1128, 14613), (2136, 9475), (5210, 8453), (4166, 11017), (4182, 11017), (5210, 8485), (4294, 11057), (4422, 10801), (5210, 8965), (5190, 11057)],
  [(5057, 10294), (6357, 9258), (4929, 10422), (4801, 10550), (6357, 9770), (5057, 11318), (2261, 13354), (94, 13057), (2132, 13354), (88, 13057), (2260, 13354), (2388, 13354), (2644, 13354), (1116, 13057), (2136, 13057), (4174, 8961), (6230, 9001), (4174, 9009), (4174, 8993), (5057, 8206), (4174, 8833), (6230, 10025), (4174, 11057), (4190, 8961), (5073, 11274), (4190, 8993), (5057, 11274), (4190, 8833), (4293, 11274), (7113, 9222)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 10 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 10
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

private def g_s1 : Graph := extend g_0 3 0

private def g_s2 : Graph := extend g_s1 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 9 (extend g_s2 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 7 (extend g_s2 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_s2 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 3 (extend g_s2 9 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4190) (b := 8961) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6230) (b := 8969) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_0
  · exact good_sound (a := 4190) (b := 8993) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_1
  · exact good_sound (a := 4190) (b := 8833) sub' (by decide)
  · exact good_sound (a := 4190) (b := 8961) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4190) (b := 9985) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact sound deg 4 3 _ sub' cert_3
  · exact good_sound (a := 4190) (b := 8961) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 4301) (b := 9218) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5202) (b := 8461) sub' (by decide)
  · exact good_sound (a := 5218) (b := 8461) sub' (by decide)
  · exact good_sound (a := 5186) (b := 10549) sub' (by decide)
  · exact good_sound (a := 4429) (b := 9346) sub' (by decide)
  · exact good_sound (a := 4301) (b := 9474) sub' (by decide)
  · exact good_sound (a := 4301) (b := 9730) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7250) (b := 8461) sub' (by decide)
  · exact good_sound (a := 5186) (b := 10549) sub' (by decide)
  · exact good_sound (a := 4301) (b := 9218) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 2 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 0 (extend g_0 3 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 5194) (b := 10549) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5194) (b := 10549) sub' (by decide)
  · exact good_sound (a := 5322) (b := 10549) sub' (by decide)
  · exact good_sound (a := 6357) (b := 9482) sub' (by decide)
  · exact good_sound (a := 6357) (b := 9738) sub' (by decide)
  · exact good_sound (a := 6357) (b := 9226) sub' (by decide)
  · exact sound deg 3 0 _ sub' cert_5
  · exact good_sound (a := 5194) (b := 10549) sub' (by decide)
  · exact good_sound (a := 6357) (b := 9226) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29178

theorem PEqualNP.Outside.L_lib_29178 :
  let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 6], [0, 6], [12, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 1, 13], [0, 1]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29178.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
