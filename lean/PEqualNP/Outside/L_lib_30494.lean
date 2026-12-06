import Mathlib

namespace PEqualNP.Outside.L_lib_30494

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [17, 18], [5, 6], [6, 19], [7, 20], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [6, 7], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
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
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [59, 60, 61, 62, 62, 62, 0, 0, 63, 64, 65, 66, 67, 68, 69, 70, 71, 62, 72, 73, 0]), (8, [47, 48, 49, 50, 50, 50, 50, 50, 0, 0, 0, 51, 52, 53, 54, 55, 56, 50, 57, 58, 51]), (20, [36, 37, 37, 38, 37, 38, 37, 0, 0, 39, 40, 37, 41, 37, 42, 37, 43, 44, 45, 46, 0]), (4, [19, 20, 21, 22, 0, 0, 0, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 22, 33, 34, 35]), (16, [5, 6, 6, 0, 0, 7, 8, 9, 10, 11, 12, 6, 13, 6, 14, 6, 0, 15, 16, 17, 18])]]

def leaves : List (List (Nat × Nat)) := [
  [(141306, 100357), (136185, 108550), (1189210, 625317), (660153, 1158470), (1189242, 100997), (135929, 109830), (140794, 100869), (136185, 109574), (141306, 104452), (136185, 124934), (1320282, 756389), (1189210, 887461), (1189242, 625285), (135929, 1158406), (141290, 34837), (139290, 7105), (163868, 7105), (131096, 7105), (1189226, 35477), (135913, 44310), (140778, 35349), (136169, 44054), (136169, 43030), (141290, 38932), (139288, 7617), (136169, 59414), (163864, 7617), (136169, 108566), (136169, 305174), (1189226, 559765), (135913, 1092886), (665514, 1083477)],
  [(660393, 1091670), (1179768, 7425), (665002, 1083989), (660393, 1092694), (665514, 1087572), (660393, 1108054), (660393, 1157206), (791465, 1222742), (660393, 1353814), (1704056, 7425), (665258, 1083733), (139770, 7169), (164348, 7169), (131576, 7169), (668331, 1083732), (665258, 1087828), (139768, 7169), (668331, 1100116), (164344, 7169), (668331, 1149268), (668331, 1345876), (655864, 7169), (665514, 34901), (139386, 1055617), (163964, 1055617), (131192, 1055617), (140666, 1055361), (665002, 35413), (140410, 1055361), (668587, 34900), (665514, 38996), (139384, 1056129)],
  [(668587, 51284), (163960, 1056129), (668587, 100436), (668587, 297044), (655480, 1056129)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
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
private theorem cert_0 : check 2 4 (extend g_0 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_0 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 2 (extend g_0 12 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 1 (extend g_0 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 0 (extend g_0 12 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_0
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_2
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_3
  · exact good_sound (a := 141306) (b := 6144) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 668329) (b := 1133910) sub' (by decide)
  · exact good_sound (a := 676521) (b := 1125718) sub' (by decide)
  · exact good_sound (a := 692905) (b := 1133910) sub' (by decide)
  · exact good_sound (a := 725673) (b := 1101142) sub' (by decide)
  · exact good_sound (a := 660137) (b := 1092950) sub' (by decide)
  · exact good_sound (a := 1189210) (b := 793249) sub' (by decide)
  · exact good_sound (a := 1189242) (b := 531073) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_4

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30494

theorem PEqualNP.Outside.L_lib_30494 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [17, 18], [5, 6], [6, 19], [7, 20], [8, 9], [9, 10], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5, 18], [4, 5], [6, 7], [7, 8]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30494.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
