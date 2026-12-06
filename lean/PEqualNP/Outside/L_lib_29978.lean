import Mathlib

namespace PEqualNP.Outside.L_lib_29978

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 12 ∧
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
  a.testBit 9 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(12, [0, 0, 81, 82, 83, 84, 85, 86, 87, 1, 105, 106, 0]), (2, [88, 3, 0, 0, 0, 95, 96, 97, 88, 98, 2, 104, 88]), (4, [99, 66, 100, 100, 0, 0, 101, 102, 99, 100, 0, 103, 99]), (8, [89, 0, 0, 90, 21, 91, 92, 89, 0, 29, 93, 94, 89]), (10, [56, 79, 58, 58, 57, 0, 0, 59, 80, 58, 0, 79, 79]), (4, [74, 73, 75, 75, 0, 0, 76, 77, 71, 75, 0, 78, 73]), (2, [20, 61, 0, 0, 0, 22, 62, 63, 64, 26, 7, 28, 61]), (4, [65, 66, 67, 68, 0, 0, 69, 70, 71, 68, 0, 72, 73]), (10, [56, 57, 58, 58, 57, 0, 0, 59, 60, 58, 0, 57, 57]), (3, [30, 31, 32, 0, 0, 0, 33, 34, 35, 32, 36, 37, 10]), (9, [38, 39, 0, 0, 38, 38, 38, 38, 40, 0, 41, 42, 11]), (10, [43, 44, 45, 45, 45, 0, 0, 46, 47, 45, 0, 48, 12]), (6, [0, 49, 50, 50, 51, 50, 0, 52, 53, 50, 54, 55, 0]), (2, [20, 21, 0, 0, 0, 22, 23, 24, 25, 26, 27, 28, 29]), (8, [15, 0, 0, 15, 16, 15, 17, 15, 0, 15, 18, 15, 19])]]

def leaves : List (List (Nat × Nat)) := [
  [(2985, 5206), (2604, 5457), (2620, 4417), (2620, 5441), (2620, 4353), (645, 4218), (518, 4593), (2725, 5210), (709, 6202), (644, 6202), (2616, 4358), (516, 4347), (1733, 6202), (2693, 5210), (1017, 4102), (653, 4194), (526, 4593), (524, 4323), (717, 6194), (652, 6194), (780, 6194), (1741, 6194), (2701, 4194), (1009, 4110), (514, 4237), (881, 4110), (2033, 4110), (2993, 4110), (1693, 4194), (1562, 4453), (1564, 4194), (1692, 4194)],
  [(1820, 4194), (3612, 4194), (622, 5393), (620, 5521), (1628, 6307), (748, 5393), (874, 5269), (1628, 6435), (2664, 5142), (1693, 6210), (749, 7186), (1564, 6210), (1692, 6210), (749, 7442), (3640, 4102), (709, 7226), (644, 7226), (3640, 4358), (661, 4202), (538, 5349), (532, 4331), (536, 5351), (725, 7210), (660, 7210), (3624, 4374), (2709, 4202), (3624, 4118), (669, 4194), (540, 4323), (733, 7202), (668, 7202), (2717, 4194)],
  [(765, 7170), (765, 7426), (2731, 5204), (1558, 6184), (2733, 5200), (1566, 6176), (2749, 4160), (2859, 5332), (2731, 5460), (634, 4357), (518, 4481), (518, 4601), (518, 4577), (518, 4545), (518, 5601), (518, 6529), (1562, 6437), (1562, 4421), (644, 4355), (516, 4227), (618, 4373), (540, 4227), (602, 7461), (666, 7461), (618, 6421), (634, 6405), (2749, 5184), (765, 6144)]]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 14 (extend g_0 11 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 4

private def g_s2 : Graph := extend g_s1 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 13 (extend g_s2 1 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 9 (extend g_s3 2 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 645) (b := 4194) sub' (by decide)
  · exact good_sound (a := 518) (b := 4593) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 5 9 _ sub' cert_2
  · exact good_sound (a := 709) (b := 6194) sub' (by decide)
  · exact good_sound (a := 644) (b := 6194) sub' (by decide)
  · exact good_sound (a := 2616) (b := 4358) sub' (by decide)
  · exact good_sound (a := 516) (b := 4323) sub' (by decide)
  · exact good_sound (a := 1733) (b := 6194) sub' (by decide)
  · exact good_sound (a := 2693) (b := 4194) sub' (by decide)
  · exact good_sound (a := 1017) (b := 4102) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_s2 1 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2620) (b := 4355) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 13 _ sub' cert_1
  · exact good_sound (a := 2733) (b := 5202) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2620) (b := 4162) sub' (by decide)
  · exact good_sound (a := 893) (b := 4226) sub' (by decide)
  · exact good_sound (a := 765) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2620) (b := 5186) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 765) (b := 4098) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact good_sound (a := 2620) (b := 4417) sub' (by decide)
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact good_sound (a := 2620) (b := 5441) sub' (by decide)
  · exact good_sound (a := 2985) (b := 5206) sub' (by decide)
  · exact good_sound (a := 2620) (b := 4353) sub' (by decide)

private def g_s4 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 6 (extend g_s4 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 5 (extend g_s4 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 4 (extend g_s4 1 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3644) (b := 4355) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 6 _ sub' cert_4
  · exact good_sound (a := 2733) (b := 5202) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_5
  · exact good_sound (a := 2749) (b := 4162) sub' (by decide)
  · exact good_sound (a := 893) (b := 4226) sub' (by decide)
  · exact good_sound (a := 765) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2749) (b := 5186) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_6
  · exact good_sound (a := 765) (b := 4098) sub' (by decide)

private def g_s5 : Graph := extend g_0 11 12

private def g_s6 : Graph := extend g_s5 1 0

private def g_s7 : Graph := extend g_s6 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 0 (extend g_s7 10 1) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 618) (b := 5397) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_7
  · exact good_sound (a := 618) (b := 5397) sub' (by decide)
  · exact good_sound (a := 1564) (b := 4355) sub' (by decide)
  · exact good_sound (a := 618) (b := 5397) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1692) (b := 4355) sub' (by decide)
  · exact good_sound (a := 618) (b := 5397) sub' (by decide)
  · exact good_sound (a := 1564) (b := 4355) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 618) (b := 7445) sub' (by decide)
  · exact good_sound (a := 618) (b := 5397) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 636) (b := 4227) sub' (by decide)
  · exact good_sound (a := 636) (b := 4227) sub' (by decide)
  · exact good_sound (a := 636) (b := 4227) sub' (by decide)
  · exact good_sound (a := 636) (b := 4227) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 764) (b := 4355) sub' (by decide)
  · exact good_sound (a := 892) (b := 4227) sub' (by decide)
  · exact good_sound (a := 636) (b := 4227) sub' (by decide)
  · exact good_sound (a := 1660) (b := 4355) sub' (by decide)
  · exact good_sound (a := 2684) (b := 4355) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_6 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1749) (b := 6186) sub' (by decide)
  · exact good_sound (a := 2733) (b := 5202) sub' (by decide)
  · exact good_sound (a := 1757) (b := 6178) sub' (by decide)
  · exact good_sound (a := 2749) (b := 4162) sub' (by decide)
  · exact good_sound (a := 893) (b := 4226) sub' (by decide)
  · exact good_sound (a := 765) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2749) (b := 5186) sub' (by decide)
  · exact good_sound (a := 765) (b := 6146) sub' (by decide)
  · exact good_sound (a := 765) (b := 4098) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2602) (b := 5461) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_0
  · exact good_sound (a := 2600) (b := 5206) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2600) (b := 5206) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2730) (b := 5461) sub' (by decide)
  · exact good_sound (a := 2858) (b := 5333) sub' (by decide)
  · exact good_sound (a := 2600) (b := 5206) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29978

theorem PEqualNP.Outside.L_lib_29978 :
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 5], [5, 10], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29978.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
