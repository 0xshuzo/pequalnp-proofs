import Mathlib

namespace PEqualNP.Outside.L_lib_29167

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 5], [2, 4], [0, 3], [5, 6], [2, 8], [6, 10], [1, 7], [1, 12], [0, 9], [0, 2], [6, 11], [6, 7], [1, 13], [1, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [115, 0, 116, 115, 188, 115, 0, 0, 188, 188, 118, 119, 187, 188]), (6, [110, 0, 111, 110, 187, 110, 0, 0, 187, 187, 113, 114, 187, 187]), (11, [157, 174, 175, 176, 177, 162, 0, 0, 177, 177, 161, 0, 4, 3]), (12, [183, 0, 184, 185, 186, 173, 183, 186, 186, 186, 172, 186, 0, 0]), (7, [178, 0, 179, 180, 181, 167, 178, 0, 181, 181, 166, 181, 0, 182]), (11, [157, 158, 159, 160, 161, 162, 0, 0, 161, 161, 161, 0, 7, 6]), (12, [169, 0, 170, 171, 172, 173, 169, 172, 172, 172, 172, 172, 0, 0]), (7, [163, 0, 164, 165, 166, 167, 163, 0, 166, 166, 166, 166, 0, 168]), (6, [141, 0, 142, 141, 9, 141, 0, 0, 151, 152, 153, 154, 155, 156]), (1, [143, 0, 0, 10, 0, 143, 143, 68, 147, 148, 149, 150, 91, 92]), (2, [0, 35, 0, 0, 36, 80, 144, 39, 40, 41, 145, 146, 44, 45]), (3, [130, 131, 132, 0, 133, 0, 0, 134, 135, 136, 137, 138, 139, 140]), (9, [0, 120, 0, 121, 122, 123, 124, 125, 122, 0, 126, 127, 128, 129]), (6, [115, 0, 116, 115, 117, 115, 0, 0, 117, 117, 118, 119, 112, 117]), (6, [110, 0, 111, 110, 112, 110, 0, 0, 112, 112, 113, 114, 112, 112]), (3, [102, 16, 108, 0, 109, 0, 0, 109, 109, 109, 101, 109, 109, 109]), (6, [103, 0, 104, 103, 105, 31, 0, 0, 105, 105, 97, 105, 106, 107]), (3, [93, 18, 100, 0, 101, 0, 0, 101, 101, 101, 101, 101, 101, 101]), (6, [94, 0, 95, 94, 96, 30, 0, 0, 96, 96, 96, 97, 98, 99]), (1, [68, 0, 0, 21, 0, 68, 20, 68, 89, 90, 68, 68, 91, 92]), (2, [0, 35, 0, 0, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]), (2, [0, 35, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78]), (2, [0, 35, 0, 0, 53, 62, 38, 63, 56, 57, 64, 65, 66, 67]), (2, [0, 35, 0, 0, 53, 54, 38, 55, 56, 57, 58, 59, 60, 61]), (1, [34, 0, 0, 25, 0, 34, 34, 46, 47, 48, 49, 50, 51, 52]), (2, [0, 35, 0, 0, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]), (6, [27, 0, 28, 27, 29, 29, 0, 0, 29, 29, 30, 31, 32, 33])]]

def leaves : List (List (Nat × Nat)) := [
  [(73, 4018), (77, 4018), (15, 880), (15, 1904), (15, 2928), (12361, 4018), (8265, 4018), (99, 28), (12521, 22), (107, 20), (75, 15540), (15529, 86), (107, 12436), (107, 788), (107, 532), (107, 15508), (107, 14484), (107, 12308), (107, 8212), (227, 28), (355, 28), (611, 28), (1123, 28), (2147, 28), (4195, 28), (8291, 28), (12521, 20), (265, 3254), (265, 150), (12521, 788), (12521, 532), (265, 3222)],
  [(265, 2198), (265, 4118), (265, 8212), (521, 3254), (521, 150), (521, 3222), (521, 2198), (521, 4118), (521, 8212), (3235, 92), (11, 20), (11, 116), (11, 84), (11, 12436), (11, 788), (11, 532), (11, 1108), (11, 2068), (11, 12308), (11, 8212), (75, 20), (75, 3124), (15529, 84), (75, 12436), (75, 788), (75, 532), (75, 3092), (75, 2068), (75, 12308), (75, 8212), (3491, 92), (3747, 92)],
  [(7331, 92), (11427, 92), (9, 1874), (105, 3986), (109, 3986), (15, 1872), (15, 3920), (12393, 3986), (8297, 3986), (13, 1874), (103, 16280), (9, 2898), (105, 2962), (109, 2962), (15, 2896), (12393, 2962), (8297, 2962), (13, 2898), (103, 15256), (105, 4882), (109, 4882), (3239, 13144), (1129, 4882), (2153, 4882), (105, 8978), (109, 8978), (3239, 9048), (1129, 8978), (2153, 8978), (12525, 786), (15525, 858), (111, 784)],
  [(79, 16304), (15533, 850), (111, 13200), (111, 16272), (111, 15248), (111, 13072), (111, 8976), (9, 882), (15, 13296), (13, 882), (12513, 28), (12429, 882), (12513, 796), (12513, 540), (15501, 882), (14477, 882), (12301, 4018), (8205, 4018), (105, 914), (109, 914), (99, 12444), (3243, 84), (107, 3092), (107, 2068), (355, 12444), (611, 12444), (1123, 12444), (2147, 12444), (353, 158), (609, 158), (1129, 914), (2153, 914)],
  [(12393, 914), (8297, 914), (3105, 94), (12521, 3858), (12513, 3100), (103, 3864), (111, 3856), (79, 3888), (233, 7954), (237, 7954), (103, 3992), (111, 3984), (79, 4016), (8425, 7954), (4329, 12050), (4333, 12050), (103, 8088), (111, 8080), (79, 8112), (12521, 2834), (12513, 2076), (103, 2840), (111, 2832), (233, 6930), (237, 6930), (103, 2968), (111, 2960), (8425, 6930), (4329, 11026), (4333, 11026), (103, 7064), (111, 7056)],
  [(3247, 13136), (3247, 9040)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 27 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 27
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

private def g_s1 : Graph := extend g_0 13 3

private def g_s2 : Graph := extend g_s1 9 5

private def g_s3 : Graph := extend g_s2 0 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 26 (extend g_s3 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 24 (extend g_s3 3 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 23 (extend g_s3 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 22 (extend g_s3 3 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 882) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_0
  · exact good_sound (a := 13) (b := 882) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 24 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12425) (b := 882) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_2
  · exact sound deg 2 22 _ sub' cert_3
  · exact good_sound (a := 15497) (b := 882) sub' (by decide)
  · exact good_sound (a := 14473) (b := 882) sub' (by decide)
  · exact good_sound (a := 12297) (b := 4018) sub' (by decide)
  · exact good_sound (a := 8201) (b := 4018) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 13304) sub' (by decide)
  · exact good_sound (a := 5) (b := 882) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 71) (b := 16312) sub' (by decide)
  · exact good_sound (a := 12421) (b := 882) sub' (by decide)
  · exact good_sound (a := 257) (b := 3262) sub' (by decide)
  · exact good_sound (a := 513) (b := 3262) sub' (by decide)
  · exact good_sound (a := 15493) (b := 882) sub' (by decide)
  · exact good_sound (a := 14469) (b := 882) sub' (by decide)
  · exact good_sound (a := 12293) (b := 4018) sub' (by decide)
  · exact good_sound (a := 8197) (b := 4018) sub' (by decide)

private def g_s4 : Graph := extend g_s1 9 7

private def g_s5 : Graph := extend g_s4 3 1

private def g_s6 : Graph := extend g_s5 6 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 19 (extend g_s6 11 4) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3105) (b := 13272) sub' (by decide)
  · exact good_sound (a := 3111) (b := 13272) sub' (by decide)
  · exact good_sound (a := 3109) (b := 13272) sub' (by decide)
  · exact good_sound (a := 3113) (b := 914) sub' (by decide)
  · exact sound deg 3 19 _ sub' cert_4
  · exact good_sound (a := 3105) (b := 13272) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3361) (b := 30) sub' (by decide)
  · exact good_sound (a := 3617) (b := 30) sub' (by decide)
  · exact good_sound (a := 3105) (b := 13272) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15401) (b := 914) sub' (by decide)
  · exact good_sound (a := 11305) (b := 914) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 105) (b := 914) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 109) (b := 914) sub' (by decide)
  · exact good_sound (a := 105) (b := 914) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 105) (b := 914) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 353) (b := 30) sub' (by decide)
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 1129) (b := 914) sub' (by decide)
  · exact good_sound (a := 2153) (b := 914) sub' (by decide)
  · exact good_sound (a := 12393) (b := 914) sub' (by decide)
  · exact good_sound (a := 8297) (b := 914) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 914) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 13) (b := 914) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)
  · exact good_sound (a := 103) (b := 16280) sub' (by decide)
  · exact good_sound (a := 103) (b := 15256) sub' (by decide)
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)
  · exact good_sound (a := 103) (b := 13208) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 17 (extend g_s1 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 15 (extend g_s1 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 14 (extend g_s1 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 13 (extend g_s1 9 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12521) (b := 786) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 15525) (b := 858) sub' (by decide)
  · exact good_sound (a := 111) (b := 784) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 15529) (b := 850) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 111) (b := 784) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 17 _ sub' cert_5
  · exact sound deg 3 15 _ sub' cert_6
  · exact sound deg 2 14 _ sub' cert_7
  · exact sound deg 2 13 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 12 (extend g_0 13 4) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 11 (extend g_s7 9 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 9 7

private def g_s9 : Graph := extend g_s8 11 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 8 (extend g_s9 3 7) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 914) sub' (by decide)
  · exact good_sound (a := 15) (b := 13264) sub' (by decide)
  · exact good_sound (a := 13) (b := 914) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12513) (b := 28) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 8 _ sub' cert_11
  · exact good_sound (a := 12513) (b := 796) sub' (by decide)
  · exact good_sound (a := 12513) (b := 540) sub' (by decide)
  · exact good_sound (a := 12513) (b := 3100) sub' (by decide)
  · exact good_sound (a := 12513) (b := 2076) sub' (by decide)
  · exact good_sound (a := 12301) (b := 914) sub' (by decide)
  · exact good_sound (a := 8205) (b := 914) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3113) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3119) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3117) (b := 13264) sub' (by decide)
  · exact good_sound (a := 3113) (b := 13264) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 3113) (b := 13264) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3361) (b := 94) sub' (by decide)
  · exact good_sound (a := 3617) (b := 94) sub' (by decide)
  · exact good_sound (a := 3113) (b := 13264) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15405) (b := 914) sub' (by decide)
  · exact good_sound (a := 11309) (b := 914) sub' (by decide)

private def g_s10 : Graph := extend g_s7 9 10

private def g_s11 : Graph := extend g_s10 3 10

private def g_s12 : Graph := extend g_s11 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 5 (extend g_s12 0 4) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 14288) sub' (by decide)
  · exact good_sound (a := 5) (b := 1874) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 5 _ sub' cert_12
  · exact absurd (by decide) hn
  · exact good_sound (a := 12481) (b := 60) sub' (by decide)
  · exact good_sound (a := 12421) (b := 1874) sub' (by decide)
  · exact good_sound (a := 257) (b := 3230) sub' (by decide)
  · exact good_sound (a := 513) (b := 3230) sub' (by decide)
  · exact good_sound (a := 13505) (b := 60) sub' (by decide)
  · exact good_sound (a := 14469) (b := 1874) sub' (by decide)
  · exact good_sound (a := 12293) (b := 3986) sub' (by decide)
  · exact good_sound (a := 8197) (b := 3986) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 41) (b := 1874) sub' (by decide)
  · exact good_sound (a := 47) (b := 14288) sub' (by decide)
  · exact good_sound (a := 45) (b := 1874) sub' (by decide)
  · exact good_sound (a := 41) (b := 1874) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12461) (b := 1874) sub' (by decide)
  · exact good_sound (a := 289) (b := 3230) sub' (by decide)
  · exact good_sound (a := 545) (b := 3230) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 14509) (b := 1874) sub' (by decide)
  · exact good_sound (a := 12333) (b := 3986) sub' (by decide)
  · exact good_sound (a := 8237) (b := 3986) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 1874) sub' (by decide)
  · exact good_sound (a := 15) (b := 14288) sub' (by decide)
  · exact good_sound (a := 13) (b := 1874) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12513) (b := 28) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12429) (b := 1874) sub' (by decide)
  · exact good_sound (a := 12513) (b := 796) sub' (by decide)
  · exact good_sound (a := 12513) (b := 540) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 14477) (b := 1874) sub' (by decide)
  · exact good_sound (a := 12301) (b := 3986) sub' (by decide)
  · exact good_sound (a := 8205) (b := 3986) sub' (by decide)

private def g_s13 : Graph := extend g_s7 9 11

private def g_s14 : Graph := extend g_s13 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 2 (extend g_s14 3 11) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 2898) sub' (by decide)
  · exact good_sound (a := 15) (b := 15312) sub' (by decide)
  · exact good_sound (a := 13) (b := 2898) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12513) (b := 28) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12429) (b := 2898) sub' (by decide)
  · exact good_sound (a := 12513) (b := 796) sub' (by decide)
  · exact good_sound (a := 12513) (b := 540) sub' (by decide)
  · exact good_sound (a := 12513) (b := 1052) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_13
  · exact good_sound (a := 12301) (b := 2962) sub' (by decide)
  · exact good_sound (a := 8205) (b := 2962) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1065) (b := 15312) sub' (by decide)
  · exact good_sound (a := 1071) (b := 15312) sub' (by decide)
  · exact good_sound (a := 1069) (b := 15312) sub' (by decide)
  · exact good_sound (a := 1065) (b := 15312) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 1065) (b := 15312) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13485) (b := 2898) sub' (by decide)
  · exact good_sound (a := 1313) (b := 94) sub' (by decide)
  · exact good_sound (a := 1569) (b := 94) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 13357) (b := 2962) sub' (by decide)
  · exact good_sound (a := 9261) (b := 2962) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 1 (extend g_s7 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 0 (extend g_s7 9 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12521) (b := 786) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 15525) (b := 858) sub' (by decide)
  · exact good_sound (a := 111) (b := 784) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_10
  · exact good_sound (a := 15533) (b := 850) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 111) (b := 784) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact node_13 deg sub'
  · exact sound deg 2 1 _ sub' cert_14
  · exact sound deg 2 0 _ sub' cert_15

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact sound deg 2 12 _ sub' cert_9
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact good_sound (a := 15777) (b := 94) sub' (by decide)
  · exact good_sound (a := 16033) (b := 94) sub' (by decide)
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact good_sound (a := 15521) (b := 94) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29167

theorem PEqualNP.Outside.L_lib_29167 :
  let N : List (List ℕ) := [[3, 5], [2, 4], [0, 3], [5, 6], [2, 8], [6, 10], [1, 7], [1, 12], [0, 9], [0, 2], [6, 11], [6, 7], [1, 13], [1, 2]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29167.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
