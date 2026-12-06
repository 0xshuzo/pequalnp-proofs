import Mathlib

namespace PEqualNP.Outside.L_lib_29930

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 8], [3, 10], [3, 11], [4, 9], [5, 6], [6, 12], [0, 7], [0, 2], [1, 2], [4, 5], [2, 3], [3, 4], [6, 13], [7, 14], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(2, [144, 145, 0, 0, 146, 56, 147, 56, 148, 56, 145, 0, 56, 56, 149]), (10, [136, 137, 0, 0, 138, 139, 140, 139, 141, 139, 0, 142, 139, 139, 143]), (2, [46, 3, 0, 0, 55, 56, 57, 56, 58, 56, 59, 0, 56, 56, 60]), (8, [47, 0, 0, 129, 130, 131, 132, 131, 0, 131, 133, 134, 131, 131, 135]), (8, [121, 0, 0, 122, 121, 121, 121, 123, 0, 121, 124, 125, 126, 127, 128]), (14, [115, 116, 117, 109, 110, 111, 0, 0, 118, 111, 119, 120, 111, 111, 0]), (14, [106, 107, 108, 109, 110, 111, 0, 0, 112, 111, 113, 114, 111, 111, 0]), (0, [0, 96, 0, 96, 97, 98, 99, 100, 0, 100, 101, 102, 103, 104, 105]), (8, [77, 0, 0, 78, 77, 79, 80, 77, 0, 77, 9, 92, 93, 94, 95]), (10, [81, 82, 0, 0, 83, 84, 85, 86, 87, 86, 0, 88, 89, 90, 91]), (4, [67, 28, 68, 28, 0, 0, 0, 69, 70, 71, 72, 73, 74, 75, 76]), (11, [61, 62, 62, 0, 0, 63, 64, 63, 65, 63, 62, 0, 63, 63, 66]), (2, [46, 13, 0, 0, 55, 56, 57, 56, 58, 56, 59, 0, 56, 56, 60]), (8, [47, 0, 0, 48, 47, 47, 49, 50, 0, 47, 51, 52, 47, 53, 54]), (0, [0, 37, 0, 38, 39, 39, 39, 40, 0, 39, 41, 42, 43, 44, 45]), (4, [26, 27, 27, 28, 0, 0, 0, 29, 30, 31, 32, 33, 34, 35, 36]), (6, [0, 17, 17, 18, 19, 19, 0, 0, 20, 19, 21, 22, 23, 24, 25])]]

def leaves : List (List (Nat × Nat)) := [
  [(3158, 13225), (3079, 632), (14, 624), (3079, 888), (14, 1648), (14, 2672), (14, 4720), (14, 25200), (14, 17008), (3270, 793), (3094, 873), (26, 2661), (3222, 873), (3143, 792), (14, 528), (14, 1552), (14, 2576), (15510, 873), (11414, 873), (19606, 873), (91, 15268), (3334, 12985), (14, 625), (14, 753), (14, 1649), (14, 2673), (14, 4721), (14, 8945), (14, 17009), (2058, 12981), (2058, 13233), (1030, 13241)],
  [(2058, 849), (2058, 1009), (2058, 14257), (1030, 15281), (2058, 25457), (2058, 29617), (2058, 12980), (347, 12964), (2058, 756), (2058, 13220), (347, 13988), (347, 29348), (3079, 12976), (3078, 12976), (347, 15012), (3143, 12976), (3334, 12976), (19527, 12976), (31, 736), (30, 736), (363, 2708), (282, 736), (111, 528), (1050, 736), (111, 2576), (363, 14996), (363, 10900), (363, 19092), (3142, 913), (3142, 921), (90, 13217), (142, 849)],
  [(1283, 668), (1026, 668), (1106, 12973), (1122, 668), (1090, 668), (90, 14241), (1282, 668), (3138, 668), (5186, 668), (25602, 668), (17410, 668), (142, 2897), (3142, 13201), (3142, 9105), (3142, 17297), (139, 2900), (155, 2916), (12459, 2900), (142, 593), (3398, 657), (1163, 2900), (142, 2641), (3398, 12945), (158, 25185), (3398, 17041), (28687, 720), (28682, 720), (28686, 720), (3159, 29224), (3143, 29232), (95, 29216), (28938, 720)],
  [(29706, 720), (30730, 720), (24591, 720), (24586, 720), (24590, 720), (24842, 720), (25610, 720), (26634, 720), (14, 881), (3159, 13224), (14, 1009), (14, 1905), (14, 2929), (14, 4977), (14, 9201), (14, 17265), (1030, 13224), (2058, 13232), (95, 13216), (2058, 1008), (95, 14240), (1030, 15272), (95, 29600), (1283, 12972), (1026, 12972), (1363, 12972), (95, 13984), (1347, 12972), (1282, 12972), (3411, 12972), (95, 30368), (1031, 15016)],
  [(1030, 15016), (1111, 15016), (1095, 15016), (1286, 15016), (17479, 15016)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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

private def g_s1 : Graph := extend g_0 7 1

private def g_s2 : Graph := extend g_s1 10 9

private def g_s3 : Graph := extend g_s2 3 2

private def g_s4 : Graph := extend g_s3 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 16 (extend g_s4 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 15 (extend g_s4 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_s4 11 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 16 _ sub' cert_0
  · exact good_sound (a := 3078) (b := 889) sub' (by decide)
  · exact good_sound (a := 3078) (b := 889) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15526) (b := 857) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_1
  · exact good_sound (a := 3206) (b := 857) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_2
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact good_sound (a := 3078) (b := 889) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15494) (b := 857) sub' (by decide)
  · exact good_sound (a := 11398) (b := 857) sub' (by decide)
  · exact good_sound (a := 19590) (b := 857) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14) (b := 881) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 14) (b := 881) sub' (by decide)
  · exact good_sound (a := 14) (b := 881) sub' (by decide)
  · exact good_sound (a := 14) (b := 881) sub' (by decide)
  · exact good_sound (a := 14) (b := 1009) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14) (b := 881) sub' (by decide)
  · exact good_sound (a := 14) (b := 1905) sub' (by decide)
  · exact good_sound (a := 14) (b := 2929) sub' (by decide)
  · exact good_sound (a := 14) (b := 4977) sub' (by decide)
  · exact good_sound (a := 14) (b := 9201) sub' (by decide)
  · exact good_sound (a := 14) (b := 17265) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 12 (extend g_s2 3 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 267) (b := 2804) sub' (by decide)
  · exact good_sound (a := 10) (b := 2677) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12458) (b := 2645) sub' (by decide)
  · exact good_sound (a := 331) (b := 15028) sub' (by decide)
  · exact good_sound (a := 138) (b := 2645) sub' (by decide)
  · exact good_sound (a := 266) (b := 15028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 15028) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_3
  · exact good_sound (a := 12426) (b := 2645) sub' (by decide)
  · exact good_sound (a := 8330) (b := 2645) sub' (by decide)
  · exact good_sound (a := 16715) (b := 15028) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1283) (b := 12972) sub' (by decide)
  · exact good_sound (a := 1026) (b := 12972) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1363) (b := 12972) sub' (by decide)
  · exact good_sound (a := 13474) (b := 605) sub' (by decide)
  · exact good_sound (a := 1347) (b := 12972) sub' (by decide)
  · exact good_sound (a := 1154) (b := 605) sub' (by decide)
  · exact good_sound (a := 1282) (b := 12972) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 3411) (b := 12972) sub' (by decide)
  · exact good_sound (a := 13442) (b := 605) sub' (by decide)
  · exact good_sound (a := 9346) (b := 605) sub' (by decide)
  · exact good_sound (a := 17731) (b := 12972) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_0 7 4) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 7 6

private def g_s6 : Graph := extend g_s5 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 10 (extend g_s6 3 5) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 3 7

private def g_s8 : Graph := extend g_s7 14 1

private def g_s9 : Graph := extend g_s8 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 8 (extend g_s9 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 7 (extend g_s9 6 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 8 _ sub' cert_6
  · exact good_sound (a := 395) (b := 2644) sub' (by decide)
  · exact good_sound (a := 3222) (b := 616) sub' (by decide)
  · exact good_sound (a := 143) (b := 592) sub' (by decide)
  · exact good_sound (a := 159) (b := 608) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 7 _ sub' cert_7
  · exact good_sound (a := 143) (b := 592) sub' (by decide)
  · exact good_sound (a := 395) (b := 3668) sub' (by decide)
  · exact good_sound (a := 143) (b := 2640) sub' (by decide)
  · exact good_sound (a := 159) (b := 4704) sub' (by decide)
  · exact good_sound (a := 159) (b := 25184) sub' (by decide)
  · exact good_sound (a := 143) (b := 16976) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 736) sub' (by decide)
  · exact good_sound (a := 26) (b := 2661) sub' (by decide)
  · exact good_sound (a := 30) (b := 736) sub' (by decide)
  · exact good_sound (a := 26) (b := 2661) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 282) (b := 736) sub' (by decide)
  · exact good_sound (a := 143) (b := 528) sub' (by decide)
  · exact good_sound (a := 1050) (b := 736) sub' (by decide)
  · exact good_sound (a := 143) (b := 2576) sub' (by decide)
  · exact good_sound (a := 28698) (b := 736) sub' (by decide)
  · exact good_sound (a := 24602) (b := 736) sub' (by decide)
  · exact good_sound (a := 16410) (b := 736) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 202) (b := 31285) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 395) (b := 31284) sub' (by decide)
  · exact good_sound (a := 3159) (b := 29224) sub' (by decide)
  · exact good_sound (a := 143) (b := 29232) sub' (by decide)
  · exact good_sound (a := 95) (b := 29216) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 202) (b := 31540) sub' (by decide)
  · exact good_sound (a := 95) (b := 29216) sub' (by decide)
  · exact good_sound (a := 395) (b := 32308) sub' (by decide)
  · exact good_sound (a := 143) (b := 31280) sub' (by decide)
  · exact good_sound (a := 95) (b := 29216) sub' (by decide)
  · exact good_sound (a := 95) (b := 29216) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 6 (extend g_s6 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 5 (extend g_s6 3 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 752) sub' (by decide)
  · exact good_sound (a := 10) (b := 2677) sub' (by decide)
  · exact good_sound (a := 14) (b := 752) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 10 _ sub' cert_5
  · exact good_sound (a := 331) (b := 15028) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 266) (b := 752) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 752) sub' (by decide)
  · exact good_sound (a := 2058) (b := 752) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_8
  · exact sound deg 2 5 _ sub' cert_9
  · exact good_sound (a := 16715) (b := 15028) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 752) sub' (by decide)
  · exact good_sound (a := 3078) (b := 752) sub' (by decide)
  · exact good_sound (a := 3078) (b := 752) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact good_sound (a := 3334) (b := 752) sub' (by decide)
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact good_sound (a := 3078) (b := 752) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact good_sound (a := 347) (b := 15012) sub' (by decide)
  · exact good_sound (a := 347) (b := 31396) sub' (by decide)

private def g_s10 : Graph := extend g_0 7 8

private def g_s11 : Graph := extend g_s10 10 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 4 (extend g_s11 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 2 (extend g_s11 3 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 267) (b := 2804) sub' (by decide)
  · exact good_sound (a := 10) (b := 2677) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12714) (b := 2645) sub' (by decide)
  · exact good_sound (a := 331) (b := 15028) sub' (by decide)
  · exact good_sound (a := 394) (b := 2645) sub' (by decide)
  · exact good_sound (a := 266) (b := 15028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1034) (b := 15028) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_11
  · exact good_sound (a := 12682) (b := 2645) sub' (by decide)
  · exact good_sound (a := 8586) (b := 2645) sub' (by decide)
  · exact good_sound (a := 16715) (b := 15028) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1283) (b := 12972) sub' (by decide)
  · exact good_sound (a := 1026) (b := 12972) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1363) (b := 12972) sub' (by decide)
  · exact good_sound (a := 13730) (b := 605) sub' (by decide)
  · exact good_sound (a := 1347) (b := 12972) sub' (by decide)
  · exact good_sound (a := 1410) (b := 605) sub' (by decide)
  · exact good_sound (a := 1282) (b := 12972) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 3411) (b := 12972) sub' (by decide)
  · exact good_sound (a := 13698) (b := 605) sub' (by decide)
  · exact good_sound (a := 9602) (b := 605) sub' (by decide)
  · exact good_sound (a := 17731) (b := 12972) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 1 (extend g_0 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 0 (extend g_0 7 11) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3159) (b := 12968) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_4
  · exact good_sound (a := 95) (b := 12960) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 95) (b := 12960) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_12
  · exact sound deg 2 0 _ sub' cert_13
  · exact good_sound (a := 95) (b := 12960) sub' (by decide)
  · exact good_sound (a := 95) (b := 12960) sub' (by decide)
  · exact good_sound (a := 95) (b := 29344) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29930

theorem PEqualNP.Outside.L_lib_29930 :
  let N : List (List ℕ) := [[2, 8], [3, 10], [3, 11], [4, 9], [5, 6], [6, 12], [0, 7], [0, 2], [1, 2], [4, 5], [2, 3], [3, 4], [6, 13], [7, 14], [6, 7]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29930.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
