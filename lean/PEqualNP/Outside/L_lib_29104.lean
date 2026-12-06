import Mathlib

namespace PEqualNP.Outside.L_lib_29104

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 10], [0, 1], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 10 ∧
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
  a.testBit 9 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(1, [33, 0, 0, 34, 35, 36, 47, 38, 39, 40, 0, 50, 51, 52]), (1, [33, 0, 0, 34, 46, 36, 47, 38, 39, 40, 0, 48, 49, 43]), (6, [27, 28, 0, 27, 27, 27, 0, 0, 4, 3, 27, 27, 44, 45]), (1, [33, 0, 0, 34, 35, 36, 37, 38, 39, 40, 0, 41, 42, 43]), (7, [29, 0, 30, 29, 29, 29, 29, 0, 0, 30, 29, 29, 31, 32]), (0, [0, 0, 18, 0, 19, 20, 21, 22, 23, 18, 24, 24, 25, 26]), (1, [7, 0, 0, 8, 9, 10, 11, 12, 13, 14, 0, 15, 16, 17])]]

def leaves : List (List (Nat × Nat)) := [
  [(515, 1028), (522, 1028), (562, 1028), (546, 1028), (706, 1028), (642, 1028), (770, 1028), (514, 1028), (2563, 1028), (12803, 1028), (8707, 1028), (517, 15370), (533, 15370), (613, 15370), (581, 15370), (901, 15370), (773, 15370), (518, 3073), (518, 15361), (518, 11265), (518, 3193), (941, 15442), (518, 3321), (685, 15698), (518, 15609), (518, 11513), (515, 7172), (522, 7172), (562, 7172), (546, 1053), (578, 1053), (642, 1053)],
  [(770, 1053), (514, 1053), (14930, 1453), (12882, 1453), (8707, 7172), (518, 15481), (518, 11385), (530, 1133), (706, 1053), (14866, 1133), (12818, 1133), (14850, 1053), (12802, 1053), (8706, 1053)]]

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

private def g_s1 : Graph := extend g_0 8 1

private def g_s2 : Graph := extend g_s1 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 6 (extend g_s2 2 10) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 5 (extend g_s3 13 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 13 4

private def g_s5 : Graph := extend g_s4 3 5

private def g_s6 : Graph := extend g_s5 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 2 (extend g_s6 5 7) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 3129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 557) (b := 15570) sub' (by decide)
  · exact good_sound (a := 518) (b := 3129) sub' (by decide)
  · exact good_sound (a := 518) (b := 3129) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_2
  · exact good_sound (a := 813) (b := 15570) sub' (by decide)
  · exact good_sound (a := 557) (b := 15570) sub' (by decide)
  · exact good_sound (a := 518) (b := 3129) sub' (by decide)
  · exact good_sound (a := 518) (b := 3129) sub' (by decide)
  · exact good_sound (a := 518) (b := 15417) sub' (by decide)
  · exact good_sound (a := 518) (b := 11321) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 1 (extend g_s5 4 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 3097) sub' (by decide)
  · exact good_sound (a := 621) (b := 15378) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 518) (b := 3097) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 621) (b := 15506) sub' (by decide)
  · exact good_sound (a := 621) (b := 15634) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_3
  · exact good_sound (a := 518) (b := 3097) sub' (by decide)
  · exact good_sound (a := 518) (b := 3097) sub' (by decide)
  · exact good_sound (a := 518) (b := 15385) sub' (by decide)
  · exact good_sound (a := 518) (b := 11289) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 3081) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 525) (b := 15410) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 589) (b := 15410) sub' (by decide)
  · exact good_sound (a := 909) (b := 15410) sub' (by decide)
  · exact good_sound (a := 781) (b := 15410) sub' (by decide)
  · exact good_sound (a := 525) (b := 15410) sub' (by decide)
  · exact good_sound (a := 518) (b := 3081) sub' (by decide)
  · exact good_sound (a := 518) (b := 3081) sub' (by decide)
  · exact good_sound (a := 518) (b := 15369) sub' (by decide)
  · exact good_sound (a := 518) (b := 11273) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 0 (extend g_s3 13 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 541) (b := 15362) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 5 _ sub' cert_1
  · exact node_4 deg sub'
  · exact good_sound (a := 541) (b := 15394) sub' (by decide)
  · exact good_sound (a := 541) (b := 15554) sub' (by decide)
  · exact good_sound (a := 541) (b := 15490) sub' (by decide)
  · exact good_sound (a := 541) (b := 15618) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_4
  · exact good_sound (a := 518) (b := 15360) sub' (by decide)
  · exact good_sound (a := 518) (b := 15360) sub' (by decide)
  · exact good_sound (a := 518) (b := 15360) sub' (by decide)
  · exact absurd rfl hne

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 540) (b := 3075) sub' (by decide)
  · exact good_sound (a := 532) (b := 3075) sub' (by decide)
  · exact good_sound (a := 612) (b := 3075) sub' (by decide)
  · exact good_sound (a := 580) (b := 3075) sub' (by decide)
  · exact good_sound (a := 900) (b := 3075) sub' (by decide)
  · exact good_sound (a := 772) (b := 3075) sub' (by decide)
  · exact good_sound (a := 516) (b := 3075) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_0
  · exact node_3 deg sub'
  · exact good_sound (a := 4612) (b := 3075) sub' (by decide)
  · exact good_sound (a := 8708) (b := 3075) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1017) (b := 1030) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1016) (b := 3075) sub' (by decide)
  · exact good_sound (a := 1008) (b := 3075) sub' (by decide)
  · exact good_sound (a := 992) (b := 3075) sub' (by decide)
  · exact good_sound (a := 960) (b := 3075) sub' (by decide)
  · exact good_sound (a := 896) (b := 3075) sub' (by decide)
  · exact good_sound (a := 768) (b := 3075) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 3065) (b := 1030) sub' (by decide)
  · exact good_sound (a := 13305) (b := 1030) sub' (by decide)
  · exact good_sound (a := 9209) (b := 1030) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 3577) sub' (by decide)
  · exact good_sound (a := 518) (b := 15865) sub' (by decide)
  · exact good_sound (a := 518) (b := 11769) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29104

theorem PEqualNP.Outside.L_lib_29104 :
  let N : List (List ℕ) := [[1, 3], [2, 10], [0, 1], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 11], [0, 12], [2, 13], [0, 2]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 10 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29104.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
