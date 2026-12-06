import Mathlib

namespace PEqualNP.Outside.L_lib_29295

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 6 ∧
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
  a.testBit 1 && b.testBit 6 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(17, [161, 162, 162, 162, 162, 162, 0, 0, 163, 164, 165, 166, 167, 162, 168, 162, 169, 0, 170, 171, 172]), (17, [149, 150, 150, 150, 150, 150, 0, 0, 151, 152, 153, 154, 155, 150, 156, 150, 157, 0, 158, 159, 160]), (5, [95, 96, 96, 96, 96, 0, 0, 97, 143, 144, 145, 101, 102, 96, 103, 96, 104, 0, 146, 147, 148]), (2, [108, 109, 0, 0, 0, 4, 111, 137, 111, 138, 114, 139, 116, 109, 117, 140, 119, 141, 121, 142, 123]), (16, [124, 125, 125, 125, 125, 0, 0, 126, 127, 128, 129, 130, 131, 125, 132, 125, 0, 133, 134, 135, 136]), (2, [108, 109, 0, 0, 0, 110, 111, 112, 111, 113, 114, 115, 116, 109, 117, 118, 119, 120, 121, 122, 123]), (5, [95, 96, 96, 96, 96, 0, 0, 97, 98, 99, 100, 101, 102, 96, 103, 96, 104, 0, 105, 106, 107]), (17, [83, 84, 84, 84, 84, 84, 0, 0, 85, 86, 87, 88, 89, 84, 90, 84, 91, 0, 92, 93, 94]), (12, [41, 0, 0, 77, 43, 78, 41, 79, 41, 41, 46, 41, 0, 80, 81, 49, 50, 82, 41, 41, 52]), (12, [41, 0, 0, 71, 43, 72, 41, 73, 41, 41, 46, 41, 0, 74, 75, 49, 50, 76, 41, 41, 52]), (12, [41, 0, 0, 65, 43, 66, 41, 67, 41, 41, 46, 41, 0, 68, 69, 49, 50, 70, 41, 41, 52]), (12, [41, 0, 0, 59, 43, 60, 41, 61, 41, 41, 46, 41, 0, 62, 63, 49, 50, 64, 41, 41, 52]), (12, [41, 0, 0, 53, 43, 54, 41, 55, 41, 41, 46, 41, 0, 56, 57, 49, 50, 58, 41, 41, 52]), (12, [41, 0, 0, 42, 43, 44, 41, 45, 41, 41, 46, 41, 0, 47, 48, 49, 50, 51, 41, 41, 52]), (16, [27, 28, 28, 29, 28, 0, 0, 30, 31, 32, 33, 34, 35, 28, 36, 28, 0, 37, 38, 39, 40]), (9, [0, 16, 17, 16, 18, 16, 19, 16, 19, 0, 0, 20, 21, 22, 23, 24, 25, 16, 19, 19, 26])]]

def leaves : List (List (Nat × Nat)) := [
  [(139946, 1381717), (141483, 852820), (141487, 852816), (174271, 787264), (141994, 1381717), (141483, 856916), (149675, 861012), (141483, 869204), (207039, 820032), (174271, 852800), (174271, 1835840), (108567, 788328), (106518, 788328), (106522, 1311556), (106646, 788328), (633627, 196), (107030, 787816), (107546, 1311556), (108566, 788328), (110614, 788328), (122902, 788328), (237718, 788328), (895771, 196), (631318, 1312104), (1155606, 787816), (172222, 793409), (533766, 39641), (139438, 858961), (533766, 6881), (533766, 6849), (172222, 794433), (541958, 47833)],
  [(533766, 56025), (204990, 826177), (172222, 858945), (533766, 137921), (172222, 1841985), (9222, 793449), (9222, 793441), (9222, 531393), (17414, 801641), (9222, 809833), (9222, 924481), (795910, 39641), (795910, 6881), (795910, 6849), (804102, 47833), (795910, 56025), (795910, 137921), (632086, 6889), (632094, 6881), (632094, 6849), (640278, 15081), (632086, 23273), (632094, 137921), (107542, 793449), (107550, 793441), (107550, 531393), (115734, 801641), (107542, 809833), (107550, 924481), (894230, 6889), (894238, 6881), (894238, 6849)],
  [(902422, 15081), (894230, 23273), (894238, 137921), (174143, 526272), (172094, 526272), (666411, 65748), (172606, 525760), (140330, 1377108), (141354, 1377108), (143402, 1377108), (155690, 1377108), (204842, 1344340), (928555, 65748), (664618, 1377108), (1188906, 852820), (43071, 657344), (41022, 657344), (41150, 919360), (535339, 65748), (41534, 656832), (9258, 65748), (43070, 657344), (45118, 657344), (57406, 657344), (106558, 657344), (797483, 65748), (565822, 1443136), (1090110, 918848), (10247, 32976), (8198, 32976), (141991, 1377624), (172090, 527301)],
  [(10887, 1312104), (10759, 525800), (172090, 528325), (10246, 526312), (172090, 531397), (172090, 543685), (174759, 1377624), (172090, 592837), (141959, 1312104), (172090, 789445), (535047, 1050088), (172090, 1575877), (108575, 526304), (106526, 526304), (106654, 788320), (632090, 4837), (109087, 525792), (107546, 527333), (108574, 526304), (110622, 526304), (122910, 526304), (237598, 526304), (894234, 4837), (633375, 1050080), (1157663, 525792), (10887, 1312096), (10759, 525792), (10246, 526304), (204858, 560069), (141959, 1312096), (535047, 1050080), (535343, 65744)],
  [(43583, 656832), (9262, 65744), (797487, 65744), (567871, 1181120), (1092159, 656832), (174143, 192), (172094, 192), (699199, 192), (174655, 192), (140330, 1381205), (141354, 857429), (143402, 855381), (155690, 857429), (204842, 824661), (961343, 192), (664618, 1381205), (1188906, 856917), (174143, 262336), (172094, 262336), (699199, 262336), (174655, 262336), (173118, 262336), (174142, 262336), (176190, 262336), (188478, 262336), (237630, 262336), (927018, 70357), (698943, 262336), (1223231, 262336)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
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
private theorem cert_0 : check 2 15 (extend g_0 7 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 7 2

private def g_s2 : Graph := extend g_s1 9 2

private def g_s3 : Graph := extend g_s2 10 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 14 (extend g_s3 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 13 (extend g_s3 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 12 (extend g_s3 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 11 (extend g_s3 2 18) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10247) (b := 559064) sub' (by decide)
  · exact good_sound (a := 8198) (b := 559064) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 139430) (b := 853848) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_1
  · exact good_sound (a := 8326) (b := 788328) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_2
  · exact good_sound (a := 8710) (b := 787816) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_3
  · exact good_sound (a := 10246) (b := 788328) sub' (by decide)
  · exact good_sound (a := 12294) (b := 788328) sub' (by decide)
  · exact good_sound (a := 8198) (b := 559064) sub' (by decide)
  · exact good_sound (a := 24582) (b := 788328) sub' (by decide)
  · exact good_sound (a := 172198) (b := 853848) sub' (by decide)
  · exact good_sound (a := 204966) (b := 821080) sub' (by decide)
  · exact good_sound (a := 139398) (b := 788328) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_4
  · exact good_sound (a := 532998) (b := 1312104) sub' (by decide)
  · exact good_sound (a := 1057286) (b := 787816) sub' (by decide)

private def g_s4 : Graph := extend g_s2 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 10 (extend g_s4 16 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 9 (extend g_s4 16 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 8 (extend g_s4 16 18) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 108575) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 106654) (b := 788320) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_5
  · exact good_sound (a := 107038) (b := 787808) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_6
  · exact good_sound (a := 108574) (b := 788320) sub' (by decide)
  · exact good_sound (a := 110622) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact good_sound (a := 122910) (b := 788320) sub' (by decide)
  · exact good_sound (a := 106526) (b := 788320) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 237726) (b := 788320) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_7
  · exact good_sound (a := 631326) (b := 1312096) sub' (by decide)
  · exact good_sound (a := 1155614) (b := 787808) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 7 (extend g_s2 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 6 (extend g_s2 10 17) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141995) (b := 1377620) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 139438) (b := 853840) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 172222) (b := 788288) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_8
  · exact good_sound (a := 172222) (b := 788288) sub' (by decide)
  · exact good_sound (a := 172222) (b := 788288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 144043) (b := 1379668) sub' (by decide)
  · exact good_sound (a := 141995) (b := 1381716) sub' (by decide)
  · exact good_sound (a := 150187) (b := 1385812) sub' (by decide)
  · exact good_sound (a := 141995) (b := 1394004) sub' (by decide)
  · exact good_sound (a := 204990) (b := 821056) sub' (by decide)
  · exact good_sound (a := 172222) (b := 853824) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_9
  · exact good_sound (a := 172222) (b := 788288) sub' (by decide)
  · exact good_sound (a := 172222) (b := 788288) sub' (by decide)
  · exact good_sound (a := 172222) (b := 1836864) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 139438) (b := 852816) sub' (by decide)
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 172222) (b := 787264) sub' (by decide)
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 172222) (b := 787264) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 141994) (b := 1381717) sub' (by decide)
  · exact good_sound (a := 144042) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 156330) (b := 1381717) sub' (by decide)
  · exact good_sound (a := 172714) (b := 1381717) sub' (by decide)
  · exact good_sound (a := 172222) (b := 852800) sub' (by decide)
  · exact good_sound (a := 139946) (b := 1379669) sub' (by decide)
  · exact good_sound (a := 172222) (b := 787264) sub' (by decide)
  · exact good_sound (a := 172222) (b := 787264) sub' (by decide)
  · exact good_sound (a := 172222) (b := 1835840) sub' (by decide)

private def g_s5 : Graph := extend g_0 7 4

private def g_s6 : Graph := extend g_s5 17 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 5 (extend g_s6 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 3 (extend g_s6 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 2 (extend g_s6 10 17) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141995) (b := 1377620) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_10
  · exact good_sound (a := 141999) (b := 1377616) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_11
  · exact good_sound (a := 172094) (b := 526272) sub' (by decide)
  · exact good_sound (a := 172094) (b := 526272) sub' (by decide)
  · exact good_sound (a := 172094) (b := 526272) sub' (by decide)
  · exact good_sound (a := 172094) (b := 526272) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 144043) (b := 1379668) sub' (by decide)
  · exact good_sound (a := 141995) (b := 1381716) sub' (by decide)
  · exact good_sound (a := 150187) (b := 1385812) sub' (by decide)
  · exact good_sound (a := 141995) (b := 1394004) sub' (by decide)
  · exact good_sound (a := 204862) (b := 559040) sub' (by decide)
  · exact good_sound (a := 172094) (b := 591808) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_12
  · exact good_sound (a := 172094) (b := 788416) sub' (by decide)
  · exact good_sound (a := 172094) (b := 526272) sub' (by decide)
  · exact good_sound (a := 172094) (b := 1574848) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 141359) (b := 65744) sub' (by decide)
  · exact good_sound (a := 139310) (b := 65744) sub' (by decide)
  · exact good_sound (a := 139310) (b := 65744) sub' (by decide)
  · exact good_sound (a := 139310) (b := 65744) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 139310) (b := 65744) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 666415) (b := 65744) sub' (by decide)
  · exact good_sound (a := 141871) (b := 65744) sub' (by decide)
  · exact good_sound (a := 140330) (b := 1381205) sub' (by decide)
  · exact good_sound (a := 141354) (b := 857429) sub' (by decide)
  · exact good_sound (a := 143402) (b := 855381) sub' (by decide)
  · exact good_sound (a := 139310) (b := 65744) sub' (by decide)
  · exact good_sound (a := 155690) (b := 857429) sub' (by decide)
  · exact good_sound (a := 172074) (b := 857429) sub' (by decide)
  · exact good_sound (a := 204842) (b := 824661) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 928559) (b := 65744) sub' (by decide)
  · exact good_sound (a := 664618) (b := 1381205) sub' (by decide)
  · exact good_sound (a := 1188906) (b := 856917) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 1 (extend g_0 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 0 (extend g_0 7 18) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 15 _ sub' cert_0
  · exact good_sound (a := 139434) (b := 854869) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 139434) (b := 854869) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 139434) (b := 854869) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 140458) (b := 1381205) sub' (by decide)
  · exact good_sound (a := 141482) (b := 857429) sub' (by decide)
  · exact good_sound (a := 143530) (b := 855381) sub' (by decide)
  · exact good_sound (a := 139434) (b := 854869) sub' (by decide)
  · exact good_sound (a := 155818) (b := 857429) sub' (by decide)
  · exact good_sound (a := 172202) (b := 857429) sub' (by decide)
  · exact good_sound (a := 204970) (b := 824661) sub' (by decide)
  · exact good_sound (a := 139434) (b := 854869) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_14
  · exact good_sound (a := 664746) (b := 1381205) sub' (by decide)
  · exact good_sound (a := 1189034) (b := 856917) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29295

theorem PEqualNP.Outside.L_lib_29295 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [15, 16], [6, 17], [7, 18], [8, 9], [19, 20], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6, 16], [5, 6], [6, 7], [7, 8], [9, 10, 20], [9, 10]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29295.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
