import Mathlib

namespace PEqualNP.Outside.L_lib_29179

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(5, [149, 150, 150, 150, 150, 0, 0, 151, 152, 153, 154, 0, 155]), (1, [140, 0, 0, 0, 141, 142, 2, 143, 144, 145, 146, 147, 148]), (11, [0, 43, 43, 43, 43, 43, 0, 4, 3, 63, 64, 0, 65]), (7, [54, 0, 55, 118, 57, 58, 54, 0, 0, 59, 60, 61, 62]), (0, [0, 0, 44, 113, 46, 47, 48, 0, 49, 50, 51, 52, 53]), (4, [131, 132, 132, 132, 0, 0, 137, 138, 139, 137, 0, 136, 137]), (4, [131, 132, 132, 132, 0, 0, 133, 134, 135, 133, 0, 136, 133]), (5, [124, 125, 125, 125, 125, 0, 0, 126, 127, 128, 129, 0, 130]), (11, [0, 85, 11, 85, 85, 85, 0, 10, 9, 121, 122, 0, 123]), (7, [54, 0, 117, 118, 57, 119, 54, 0, 0, 95, 60, 120, 62]), (0, [0, 0, 112, 113, 46, 114, 48, 0, 115, 92, 51, 116, 53]), (8, [72, 0, 0, 109, 74, 110, 72, 72, 0, 76, 77, 111, 43]), (10, [104, 105, 105, 105, 105, 0, 0, 106, 107, 29, 0, 108, 31]), (4, [96, 97, 97, 97, 0, 0, 98, 99, 100, 101, 0, 102, 103]), (7, [54, 0, 93, 94, 57, 58, 54, 0, 0, 95, 60, 61, 62]), (0, [0, 0, 89, 90, 46, 47, 48, 0, 91, 92, 51, 52, 53]), (2, [79, 80, 0, 0, 0, 81, 82, 83, 84, 85, 86, 87, 88]), (8, [72, 0, 0, 73, 74, 75, 72, 72, 0, 76, 77, 78, 43]), (1, [40, 0, 0, 0, 41, 42, 19, 66, 67, 68, 69, 70, 71]), (11, [0, 43, 43, 43, 43, 43, 0, 21, 20, 63, 64, 0, 65]), (7, [54, 0, 55, 56, 57, 58, 54, 0, 0, 59, 60, 61, 62]), (0, [0, 0, 44, 45, 46, 47, 48, 0, 49, 50, 51, 52, 53]), (4, [32, 33, 34, 33, 0, 0, 35, 36, 37, 38, 0, 39, 35]), (10, [24, 25, 25, 26, 25, 0, 0, 27, 28, 29, 0, 30, 31])]]

def leaves : List (List (Nat × Nat)) := [
  [(1047, 4712), (1046, 4712), (1050, 453), (1174, 4712), (1302, 4712), (1562, 453), (3095, 4712), (5146, 453), (23, 4712), (26, 1477), (22, 4712), (3111, 4184), (150, 4712), (278, 4712), (3111, 4696), (2071, 4712), (3, 4216), (5138, 1005), (2083, 5208), (2110, 4545), (2234, 4165), (4102, 1113), (2734, 1105), (5150, 97), (2238, 65), (2238, 4417), (4102, 1617), (2238, 1089), (5150, 2113), (2238, 4161), (2366, 193), (2362, 4293)],
  [(4102, 1241), (2862, 1233), (5150, 225), (4102, 1745), (2366, 1217), (5150, 2241), (2366, 4289), (2622, 4545), (3134, 4545), (6698, 1493), (130, 5208), (258, 5208), (2595, 5208), (5122, 1005), (2051, 5208), (4098, 1005), (2110, 449), (2102, 969), (2606, 1489), (5150, 481), (2110, 961), (2110, 1473), (5150, 2497), (7, 4192), (6, 4192), (5146, 485), (2106, 453), (134, 4192), (262, 4192), (2106, 965), (2106, 1477), (5146, 2501)],
  [(2106, 4549), (2730, 1109), (2230, 585), (2730, 1365), (2238, 577), (2858, 1237), (2358, 713), (2366, 705), (31, 4192), (30, 4192), (3626, 469), (158, 4192), (286, 4192), (542, 4192), (2079, 4192), (3626, 4565), (1055, 4704), (1054, 4704), (1182, 4704), (1310, 4704), (3103, 4704), (2102, 457), (1566, 481), (1566, 2497), (2234, 581), (2230, 73), (1566, 97), (2234, 837), (1566, 2113), (2362, 709), (2358, 201), (1566, 225)],
  [(1566, 2241), (2602, 1493), (3130, 965), (6202, 965), (63, 6720), (62, 6720), (190, 6720), (318, 6720), (554, 1493), (1086, 6720), (4154, 3013), (31, 4704), (30, 4704), (3119, 4688), (3115, 5076), (3115, 4948), (2079, 4704), (3111, 4688), (158, 4704), (286, 4704), (3, 4720), (5138, 461), (2083, 5712), (130, 5712), (258, 5712), (5650, 461), (5122, 501), (2051, 5712), (4098, 501), (63, 6208), (62, 6208), (190, 6208)],
  [(318, 6208), (574, 6208), (1086, 6208), (4650, 1493)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 24 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 24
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

private def g_s1 : Graph := extend g_0 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 23 (extend g_s1 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 22 (extend g_s1 2 10) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 12

private def g_s3 : Graph := extend g_s2 6 1

private def g_s4 : Graph := extend g_s3 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 18 (extend g_s4 10 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1047) (b := 4712) sub' (by decide)
  · exact good_sound (a := 1046) (b := 4712) sub' (by decide)
  · exact good_sound (a := 1046) (b := 4712) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4545) sub' (by decide)
  · exact good_sound (a := 1046) (b := 4712) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1174) (b := 4712) sub' (by decide)
  · exact good_sound (a := 1302) (b := 4712) sub' (by decide)
  · exact good_sound (a := 1566) (b := 4545) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3095) (b := 4712) sub' (by decide)
  · exact sound deg 4 18 _ sub' cert_2

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4102) (b := 505) sub' (by decide)
  · exact good_sound (a := 4102) (b := 497) sub' (by decide)
  · exact good_sound (a := 4102) (b := 481) sub' (by decide)
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4102) (b := 1009) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1473) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2497) sub' (by decide)
  · exact node_4 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 2603) (b := 1108) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1112) sub' (by decide)
  · exact good_sound (a := 2607) (b := 1104) sub' (by decide)
  · exact good_sound (a := 4102) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2603) (b := 1492) sub' (by decide)
  · exact good_sound (a := 2603) (b := 1364) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1616) sub' (by decide)
  · exact good_sound (a := 2111) (b := 1088) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2112) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 4216) sub' (by decide)
  · exact good_sound (a := 6) (b := 4216) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 5208) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_0
  · exact good_sound (a := 134) (b := 5208) sub' (by decide)
  · exact good_sound (a := 262) (b := 5208) sub' (by decide)
  · exact good_sound (a := 2599) (b := 5208) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_1
  · exact good_sound (a := 2055) (b := 5208) sub' (by decide)
  · exact node_2 deg sub'

private def g_s5 : Graph := extend g_0 12 5

private def g_s6 : Graph := extend g_s5 10 12

private def g_s7 : Graph := extend g_s6 6 1

private def g_s8 : Graph := extend g_s7 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s8 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 16 (extend g_s8 11 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 15 (extend g_s8 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 14 (extend g_s8 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 13 (extend g_s8 11 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2602) (b := 1493) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_3
  · exact good_sound (a := 2602) (b := 1493) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_4
  · exact good_sound (a := 2602) (b := 1493) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 15 _ sub' cert_5
  · exact sound deg 2 14 _ sub' cert_6
  · exact good_sound (a := 2602) (b := 1493) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 6698) (b := 1493) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 527) (b := 4192) sub' (by decide)
  · exact good_sound (a := 526) (b := 4192) sub' (by decide)
  · exact good_sound (a := 526) (b := 4192) sub' (by decide)
  · exact good_sound (a := 526) (b := 4192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 654) (b := 4192) sub' (by decide)
  · exact good_sound (a := 782) (b := 4192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 5642) (b := 501) sub' (by decide)
  · exact good_sound (a := 2575) (b := 4192) sub' (by decide)
  · exact good_sound (a := 4618) (b := 501) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 2603) (b := 1108) sub' (by decide)
  · exact good_sound (a := 5142) (b := 616) sub' (by decide)
  · exact good_sound (a := 2607) (b := 1104) sub' (by decide)
  · exact good_sound (a := 5150) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2603) (b := 1492) sub' (by decide)
  · exact good_sound (a := 2603) (b := 1364) sub' (by decide)
  · exact good_sound (a := 5150) (b := 608) sub' (by decide)
  · exact good_sound (a := 2111) (b := 1088) sub' (by decide)
  · exact good_sound (a := 5150) (b := 2112) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1055) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1182) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1310) (b := 4192) sub' (by decide)
  · exact good_sound (a := 1566) (b := 4192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3103) (b := 4192) sub' (by decide)
  · exact node_6 deg sub'

private def g_s9 : Graph := extend g_0 12 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 12 (extend g_s9 2 6) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 2 9

private def g_s11 : Graph := extend g_s10 10 9

private def g_s12 : Graph := extend g_s11 3 6

private def g_s13 : Graph := extend g_s12 1 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 8 (extend g_s13 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 7 (extend g_s13 9 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 8 _ sub' cert_9
  · exact good_sound (a := 522) (b := 501) sub' (by decide)
  · exact good_sound (a := 2107) (b := 4676) sub' (by decide)
  · exact good_sound (a := 2103) (b := 4680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2111) (b := 4672) sub' (by decide)
  · exact good_sound (a := 2107) (b := 5060) sub' (by decide)
  · exact good_sound (a := 2107) (b := 4932) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2111) (b := 5696) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_10
  · exact good_sound (a := 2111) (b := 4672) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 4720) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1554) (b := 461) sub' (by decide)
  · exact good_sound (a := 2083) (b := 5712) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 130) (b := 5712) sub' (by decide)
  · exact good_sound (a := 258) (b := 5712) sub' (by decide)
  · exact good_sound (a := 1554) (b := 461) sub' (by decide)
  · exact good_sound (a := 1554) (b := 461) sub' (by decide)
  · exact good_sound (a := 2051) (b := 5712) sub' (by decide)
  · exact good_sound (a := 4098) (b := 997) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 6 (extend g_s11 3 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 4720) sub' (by decide)
  · exact good_sound (a := 14) (b := 4720) sub' (by decide)
  · exact good_sound (a := 14) (b := 4720) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2095) (b := 5712) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 142) (b := 5712) sub' (by decide)
  · exact good_sound (a := 270) (b := 5712) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 6 _ sub' cert_11
  · exact good_sound (a := 2063) (b := 5712) sub' (by decide)
  · exact good_sound (a := 4106) (b := 997) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1055) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1182) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1310) (b := 4704) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 3103) (b := 4704) sub' (by decide)
  · exact good_sound (a := 5146) (b := 997) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 5 (extend g_s9 2 10) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s9 2 12

private def g_s15 : Graph := extend g_s14 6 1

private def g_s16 : Graph := extend g_s15 8 12

private def g_s17 : Graph := extend g_s16 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 1 (extend g_s17 3 6) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 4720) sub' (by decide)
  · exact good_sound (a := 14) (b := 4545) sub' (by decide)
  · exact good_sound (a := 14) (b := 4545) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2095) (b := 5712) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_13
  · exact good_sound (a := 142) (b := 5712) sub' (by decide)
  · exact good_sound (a := 270) (b := 5712) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5130) (b := 501) sub' (by decide)
  · exact good_sound (a := 2063) (b := 5712) sub' (by decide)
  · exact good_sound (a := 4106) (b := 501) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1055) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1054) (b := 4704) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1182) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1310) (b := 4704) sub' (by decide)
  · exact good_sound (a := 1566) (b := 4545) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3103) (b := 4704) sub' (by decide)
  · exact node_17 deg sub'

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4102) (b := 505) sub' (by decide)
  · exact good_sound (a := 4102) (b := 497) sub' (by decide)
  · exact good_sound (a := 4102) (b := 481) sub' (by decide)
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact good_sound (a := 4102) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4102) (b := 1009) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1473) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2497) sub' (by decide)
  · exact node_16 deg sub'

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 2603) (b := 1108) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1112) sub' (by decide)
  · exact good_sound (a := 2607) (b := 1104) sub' (by decide)
  · exact good_sound (a := 4102) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2603) (b := 1492) sub' (by decide)
  · exact good_sound (a := 2603) (b := 1364) sub' (by decide)
  · exact good_sound (a := 4102) (b := 1616) sub' (by decide)
  · exact good_sound (a := 2111) (b := 1088) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2112) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 4720) sub' (by decide)
  · exact good_sound (a := 6) (b := 4720) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 5712) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_8
  · exact good_sound (a := 134) (b := 5712) sub' (by decide)
  · exact good_sound (a := 262) (b := 5712) sub' (by decide)
  · exact node_10 deg sub'
  · exact sound deg 2 5 _ sub' cert_12
  · exact good_sound (a := 2055) (b := 5712) sub' (by decide)
  · exact node_14 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 0 (extend g_0 12 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2603) (b := 5204) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2607) (b := 5200) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2111) (b := 4160) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5588) sub' (by decide)
  · exact good_sound (a := 2603) (b := 5460) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2111) (b := 5184) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_14
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29179

theorem PEqualNP.Outside.L_lib_29179 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 9], [5, 10], [6, 11], [0, 12], [1, 8], [1, 2], [4, 5], [5, 6], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 13 →
    (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29179.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
