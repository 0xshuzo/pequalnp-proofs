import Mathlib

namespace PEqualNP.Outside.L_lib_29198

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [5, 6], [3, 9], [4, 10], [1, 11], [6, 12], [0, 2], [2, 3, 8], [2, 3], [3, 4], [1, 4], [1, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(5, [71, 1, 71, 71, 71, 0, 0, 71, 76, 77, 78, 71, 0]), (10, [72, 0, 72, 72, 0, 21, 73, 72, 74, 75, 0, 38, 39]), (4, [48, 0, 48, 48, 0, 49, 3, 48, 67, 68, 69, 0, 70]), (9, [50, 12, 50, 0, 0, 51, 12, 50, 52, 0, 16, 4, 66]), (10, [53, 0, 53, 53, 0, 54, 5, 53, 63, 64, 0, 38, 65]), (12, [0, 55, 56, 57, 26, 55, 0, 58, 59, 60, 61, 62, 0]), (2, [40, 41, 0, 0, 42, 43, 41, 40, 44, 0, 45, 46, 47]), (10, [19, 0, 20, 19, 0, 21, 8, 19, 36, 37, 0, 38, 39]), (11, [22, 0, 22, 22, 22, 0, 9, 22, 32, 33, 34, 0, 35]), (12, [0, 23, 24, 25, 26, 23, 0, 27, 28, 29, 30, 31, 0]), (9, [11, 12, 12, 0, 0, 13, 12, 14, 15, 0, 16, 17, 18])]]

def leaves : List (List (Nat × Nat)) := [
  [(645, 82), (6329, 582), (4773, 82), (6457, 710), (6329, 838), (6329, 1606), (6821, 82), (4741, 82), (1161, 598), (1165, 98), (5289, 598), (2205, 98), (2269, 4130), (1225, 4662), (2773, 5162), (1229, 4146), (2901, 5290), (2773, 5418), (1229, 4658), (2269, 5154), (1229, 6178), (2461, 98), (2717, 98), (3229, 98), (6301, 98), (1417, 598), (1677, 98), (7337, 598), (5257, 598), (133, 634), (6329, 70), (6325, 1610)],
  [(4261, 1610), (6329, 326), (6329, 1094), (6309, 1610), (4229, 1610), (157, 2146), (4285, 2114), (645, 2114), (4773, 2114), (901, 2114), (1165, 2114), (5293, 2114), (221, 4130), (217, 6694), (725, 5162), (345, 6822), (217, 6950), (221, 6690), (221, 5154), (221, 6178), (1421, 2114), (1677, 2114), (5261, 2114), (4741, 2114), (413, 2146), (669, 2146), (1181, 2146), (4253, 2114), (2237, 4162), (1165, 4162), (1229, 34), (1421, 4162)],
  [(1677, 4162), (2493, 4162), (2749, 4162), (3261, 4162)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 11 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 11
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
private theorem cert_0 : check 2 10 (extend g_0 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 7 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 6 (extend g_0 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 2 (extend g_0 6 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 0 (extend g_0 6 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 6333) (b := 66) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6837) (b := 1098) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_0
  · exact sound deg 4 7 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 6965) (b := 1226) sub' (by decide)
  · exact good_sound (a := 6837) (b := 1354) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_2
  · exact good_sound (a := 6333) (b := 1090) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_3
  · exact sound deg 3 0 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29198

theorem PEqualNP.Outside.L_lib_29198 :
  let N : List (List ℕ) := [[7, 8], [5, 6], [3, 9], [4, 10], [1, 11], [6, 12], [0, 2], [2, 3, 8], [2, 3], [3, 4], [1, 4], [1, 5], [0, 6]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29198.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
