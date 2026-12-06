import Mathlib

namespace PEqualNP.Outside.L_lib_30841

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [7, 8], [3, 11], [5, 6], [9, 14], [1, 6], [12, 13, 17], [4, 8], [4, 9], [10, 15], [0, 16], [3, 5], [1, 7, 13], [1, 7], [9, 10], [0, 10], [0, 2], [1, 7, 13]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 4 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 4 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [62, 63, 64, 65, 66, 67, 68, 69, 63, 0, 0, 70, 71, 72, 73, 0, 74, 75]), (13, [41, 0, 41, 41, 41, 41, 41, 0, 2, 41, 41, 57, 41, 0, 58, 59, 60, 61]), (7, [42, 43, 44, 45, 0, 46, 47, 0, 0, 48, 49, 50, 51, 52, 53, 54, 55, 56]), (3, [31, 32, 31, 0, 31, 0, 0, 33, 32, 31, 31, 34, 35, 36, 37, 38, 39, 40]), (0, [0, 19, 0, 0, 20, 21, 22, 23, 19, 20, 20, 24, 25, 26, 27, 28, 29, 30]), (15, [0, 6, 7, 8, 9, 10, 11, 12, 6, 9, 0, 13, 14, 15, 16, 0, 17, 18])]]

def leaves : List (List (Nat × Nat)) := [
  [(33538, 21721), (35622, 21721), (2343, 37592), (431, 33296), (33570, 21721), (303, 37584), (303, 33424), (35618, 21721), (303, 37520), (303, 41616), (431, 49680), (101158, 21721), (303, 164496), (33539, 87260), (426, 1553), (33571, 87260), (298, 5841), (298, 1681), (35619, 87260), (298, 5777), (298, 9873), (426, 17937), (426, 34321), (426, 67089), (298, 132753), (4546, 1565), (33547, 93428), (4418, 1693), (4546, 3613), (37643, 93428), (4418, 9885), (4546, 17949)],
  [(4546, 34333), (4546, 67101), (4418, 132765), (386, 13949), (131, 79740), (130, 14205), (2214, 14169), (138, 16245), (162, 14173), (4290, 1853), (33411, 95612), (68774, 45913), (2210, 14173), (4226, 10109), (8322, 1853), (85158, 45913), (32899, 79740), (67750, 14169), (131202, 14205), (386, 15997), (386, 30333), (386, 46717), (386, 79485), (386, 145021), (101670, 4825), (770, 21757), (2854, 21721), (35111, 4824), (33199, 528), (802, 21725), (33071, 8912), (33071, 656)],
  [(2850, 21721), (33071, 4752), (33071, 8848), (33199, 16912), (68390, 21721), (33071, 131728)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
private theorem cert_0 : check 2 5 (extend g_0 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_0 8 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 3 (extend g_0 8 6) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 8 7

private def g_s2 : Graph := extend g_s1 3 7

private def g_s3 : Graph := extend g_s2 0 7

private def g_s4 : Graph := extend g_s3 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 1 (extend g_s4 1 4) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4171) (b := 69428) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 46) (b := 1681) sub' (by decide)
  · exact good_sound (a := 42) (b := 1681) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_3
  · exact good_sound (a := 34) (b := 5853) sub' (by decide)
  · exact good_sound (a := 4162) (b := 1853) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 37451) (b := 85300) sub' (by decide)
  · exact good_sound (a := 66606) (b := 33425) sub' (by decide)
  · exact good_sound (a := 2090) (b := 33425) sub' (by decide)
  · exact good_sound (a := 4098) (b := 1853) sub' (by decide)
  · exact good_sound (a := 8194) (b := 1853) sub' (by decide)
  · exact good_sound (a := 82990) (b := 33425) sub' (by decide)
  · exact good_sound (a := 36939) (b := 69428) sub' (by decide)
  · exact good_sound (a := 65582) (b := 33425) sub' (by decide)
  · exact good_sound (a := 131074) (b := 1853) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 37707) (b := 85172) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact good_sound (a := 386) (b := 1597) sub' (by decide)
  · exact good_sound (a := 386) (b := 3645) sub' (by decide)
  · exact good_sound (a := 41803) (b := 89268) sub' (by decide)
  · exact good_sound (a := 37707) (b := 93364) sub' (by decide)
  · exact good_sound (a := 386) (b := 17981) sub' (by decide)
  · exact good_sound (a := 386) (b := 34365) sub' (by decide)
  · exact good_sound (a := 386) (b := 67133) sub' (by decide)
  · exact good_sound (a := 37707) (b := 216244) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 33539) (b := 87292) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 386) (b := 1553) sub' (by decide)
  · exact good_sound (a := 33571) (b := 87260) sub' (by decide)
  · exact good_sound (a := 37699) (b := 83100) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 33539) (b := 87292) sub' (by decide)
  · exact good_sound (a := 386) (b := 1553) sub' (by decide)
  · exact good_sound (a := 386) (b := 1553) sub' (by decide)
  · exact good_sound (a := 35619) (b := 87260) sub' (by decide)
  · exact good_sound (a := 37635) (b := 91356) sub' (by decide)
  · exact good_sound (a := 41731) (b := 87260) sub' (by decide)
  · exact good_sound (a := 386) (b := 17937) sub' (by decide)
  · exact good_sound (a := 386) (b := 34321) sub' (by decide)
  · exact good_sound (a := 386) (b := 67089) sub' (by decide)
  · exact good_sound (a := 164611) (b := 87260) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 386) (b := 1565) sub' (by decide)
  · exact good_sound (a := 33547) (b := 89332) sub' (by decide)
  · exact good_sound (a := 386) (b := 1565) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 386) (b := 1565) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 33547) (b := 89332) sub' (by decide)
  · exact good_sound (a := 386) (b := 1565) sub' (by decide)
  · exact good_sound (a := 386) (b := 1565) sub' (by decide)
  · exact good_sound (a := 386) (b := 3613) sub' (by decide)
  · exact good_sound (a := 37643) (b := 93428) sub' (by decide)
  · exact good_sound (a := 41739) (b := 216308) sub' (by decide)
  · exact good_sound (a := 386) (b := 17949) sub' (by decide)
  · exact good_sound (a := 386) (b := 34333) sub' (by decide)
  · exact good_sound (a := 386) (b := 67101) sub' (by decide)
  · exact good_sound (a := 164619) (b := 93428) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 0 (extend g_0 8 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_0
  · exact good_sound (a := 258) (b := 5885) sub' (by decide)
  · exact good_sound (a := 2342) (b := 5849) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 290) (b := 5853) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_2
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 68902) (b := 37593) sub' (by decide)
  · exact good_sound (a := 2338) (b := 37593) sub' (by decide)
  · exact good_sound (a := 4354) (b := 41689) sub' (by decide)
  · exact good_sound (a := 8450) (b := 37593) sub' (by decide)
  · exact good_sound (a := 85286) (b := 37593) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_4
  · exact good_sound (a := 67878) (b := 37593) sub' (by decide)
  · exact good_sound (a := 131330) (b := 37593) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30841

theorem PEqualNP.Outside.L_lib_30841 :
  let N : List (List ℕ) := [[2, 3], [7, 8], [3, 11], [5, 6], [9, 14], [1, 6], [12, 13, 17], [4, 8], [4, 9], [10, 15], [0, 16], [3, 5], [1, 7, 13], [1, 7], [9, 10], [0, 10], [0, 2], [1, 7, 13]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30841.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
