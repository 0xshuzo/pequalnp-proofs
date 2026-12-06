import Mathlib

namespace PEqualNP.Outside.L_lib_29261

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [9, 10], [0, 10, 19], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 17 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 20).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 20) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 20) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 20 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 20 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 17 && closed g a && closed g b &&
    (List.range 20).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 20) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 17 < 20) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(7, [201, 202, 203, 202, 204, 202, 205, 0, 0, 0, 202, 206, 207, 208, 202, 209, 210, 202, 211, 212]), (16, [192, 169, 192, 0, 0, 193, 194, 195, 173, 192, 169, 196, 192, 197, 198, 199, 0, 192, 200, 192]), (4, [72, 72, 72, 72, 0, 0, 0, 130, 3, 72, 143, 72, 144, 72, 145, 72, 146, 72, 72, 147]), (16, [184, 184, 184, 0, 0, 185, 186, 187, 183, 184, 188, 184, 189, 184, 190, 184, 0, 184, 184, 191]), (16, [114, 114, 114, 0, 0, 182, 183, 116, 183, 114, 117, 114, 118, 114, 119, 114, 0, 114, 114, 120]), (12, [102, 0, 0, 103, 6, 105, 180, 107, 180, 102, 108, 102, 0, 109, 110, 181, 112, 102, 102, 113]), (16, [28, 169, 28, 0, 0, 170, 171, 172, 173, 28, 174, 28, 175, 176, 177, 178, 0, 28, 28, 179]), (12, [148, 0, 0, 149, 104, 150, 106, 151, 106, 148, 8, 164, 0, 165, 166, 111, 167, 148, 168, 148]), (19, [0, 152, 153, 154, 155, 97, 156, 98, 156, 157, 0, 158, 99, 159, 160, 161, 162, 157, 163, 0]), (4, [72, 72, 72, 72, 0, 0, 0, 130, 10, 72, 143, 72, 144, 72, 145, 72, 146, 72, 72, 147]), (12, [131, 0, 0, 132, 104, 133, 134, 135, 136, 131, 137, 131, 0, 138, 139, 140, 141, 131, 131, 142]), (12, [121, 0, 0, 122, 104, 123, 106, 124, 106, 121, 125, 121, 0, 126, 127, 111, 128, 121, 121, 129]), (16, [114, 114, 114, 0, 0, 115, 49, 116, 49, 114, 117, 114, 118, 114, 119, 114, 0, 114, 114, 120]), (12, [102, 0, 0, 103, 104, 105, 106, 107, 106, 102, 108, 102, 0, 109, 110, 111, 112, 102, 102, 113]), (19, [0, 95, 56, 96, 58, 97, 60, 98, 62, 63, 0, 64, 99, 66, 100, 68, 101, 63, 63, 0]), (4, [70, 71, 70, 72, 0, 0, 0, 73, 16, 70, 89, 90, 70, 91, 92, 93, 70, 70, 70, 94]), (19, [0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 0, 83, 84, 85, 86, 87, 88, 82, 82, 0]), (19, [0, 37, 56, 57, 58, 59, 60, 61, 62, 63, 0, 64, 65, 66, 67, 68, 69, 63, 63, 0]), (16, [44, 45, 44, 0, 0, 46, 47, 48, 49, 44, 50, 51, 44, 52, 53, 54, 0, 44, 44, 55]), (4, [33, 34, 33, 35, 0, 0, 0, 36, 37, 33, 38, 39, 33, 40, 41, 42, 33, 33, 33, 43]), (16, [21, 22, 21, 0, 0, 23, 24, 25, 26, 21, 27, 28, 21, 29, 30, 31, 0, 21, 21, 32])]]

def leaves : List (List (Nat × Nat)) := [
  [(8666, 463365), (6353, 476678), (8666, 463397), (106950, 397873), (8538, 463493), (795354, 201989), (8666, 464389), (8666, 461317), (16858, 471557), (8666, 479749), (8666, 496133), (8666, 987653), (8682, 463381), (6337, 476694), (6337, 435742), (8554, 463509), (795370, 202005), (8682, 464405), (8682, 461333), (16874, 471573), (8682, 479765), (8682, 430613), (8682, 987669), (472, 463365), (472, 477703), (472, 463397), (100549, 411162), (344, 463493), (363461, 148506), (472, 464389), (472, 461317), (472, 471557)],
  [(472, 479749), (472, 496133), (472, 987653), (820180, 152619), (787176, 202005), (787408, 152619), (344, 918176), (787392, 152619), (344, 918144), (43231, 918272), (43231, 918016), (822228, 152619), (824276, 150571), (828372, 152619), (836564, 144427), (820176, 152619), (852944, 152619), (480, 463381), (480, 477719), (480, 436767), (352, 463509), (795338, 202005), (10443, 983828), (787144, 202005), (43215, 918288), (787168, 202005), (787136, 202005), (352, 918144), (43215, 918272), (43215, 918016), (797386, 202005), (10443, 987924)],
  [(795336, 202005), (10443, 1000212), (819912, 202005), (43215, 983824), (480, 464405), (480, 461333), (480, 471573), (480, 479765), (480, 430613), (480, 987669), (36181, 672426), (44375, 656040), (44383, 656032), (44383, 656000), (36181, 676522), (44375, 672424), (44375, 721576), (41438, 399873), (41302, 400041), (269265, 205870), (41310, 400033), (269249, 205870), (41310, 400001), (41438, 400897), (49494, 408233), (41302, 416425), (302033, 205870), (41302, 465577), (41438, 924161), (472, 502279), (472, 502311), (344, 502407)],
  [(472, 503303), (472, 506375), (472, 518663), (472, 1026567), (472, 399873), (269033, 214294), (344, 400033), (344, 400001), (472, 400897), (277225, 214294), (285417, 206102), (334801, 173102), (472, 924161), (352, 436895), (480, 399873), (269001, 214294), (269025, 214294), (268993, 214294), (352, 400001), (269249, 214070), (480, 400897), (277193, 214294), (285385, 206102), (301769, 214294), (334537, 181526), (480, 924161), (480, 437791), (480, 440863), (480, 453151), (480, 502303), (480, 961055), (42462, 659969)],
  [(42326, 660137), (42334, 660129), (42334, 660097), (828382, 136193), (820188, 136193), (787416, 136193), (787408, 136193), (787392, 136193), (44511, 655872), (830430, 136193), (828380, 136193), (836572, 136193), (820184, 136193), (852952, 136193), (44511, 918016), (42462, 662017), (50518, 668329), (42326, 676521), (42326, 725673), (42462, 397825), (269265, 214022), (8538, 461477), (106950, 399921), (8538, 461445), (269009, 214278), (8666, 462341), (8666, 465413), (16858, 469509), (8666, 477701), (8666, 494085), (8666, 985605), (269249, 173118)],
  [(74070, 432809), (344, 502439), (363461, 148538), (480, 502279), (363237, 148762), (363205, 148762), (352, 502407), (480, 503303), (480, 506375), (480, 518663), (480, 1026567), (9690, 725509), (9562, 725669), (107974, 660017), (9562, 725637), (9690, 723461), (17882, 733701), (9690, 741893), (9690, 758277), (9690, 463365), (35029, 411178), (297813, 148650), (32980, 404011), (208, 436783), (192, 436799), (35028, 673322), (297813, 152746), (41172, 673322), (32976, 673322), (297813, 214186), (297173, 673322), (297813, 672938)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 21 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (20, [])
      decide (v < 20 ∧ (g v).length < 3) && (List.range 20).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 21
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 20) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 20, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 20, w ≠ v → w ∉ g v →
      (∀ u < 20, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 20, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (20, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 5 0

private def g_s2 : Graph := extend g_s1 7 0

private def g_s3 : Graph := extend g_s2 8 1

private def g_s4 : Graph := extend g_s3 19 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 20 (extend g_s4 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s4 12 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 41438) (b := 397825) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 41430) (b := 397865) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_0
  · exact good_sound (a := 41438) (b := 397857) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_1
  · exact good_sound (a := 41310) (b := 397953) sub' (by decide)
  · exact good_sound (a := 828126) (b := 136449) sub' (by decide)
  · exact good_sound (a := 41438) (b := 397825) sub' (by decide)
  · exact good_sound (a := 41438) (b := 398849) sub' (by decide)
  · exact good_sound (a := 41438) (b := 399873) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 49622) (b := 406057) sub' (by decide)
  · exact good_sound (a := 41430) (b := 414249) sub' (by decide)
  · exact good_sound (a := 74198) (b := 430633) sub' (by decide)
  · exact good_sound (a := 41430) (b := 463401) sub' (by decide)
  · exact good_sound (a := 41438) (b := 397825) sub' (by decide)
  · exact good_sound (a := 41438) (b := 397825) sub' (by decide)
  · exact good_sound (a := 41438) (b := 922113) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 820180) (b := 152619) sub' (by decide)
  · exact good_sound (a := 41302) (b := 918184) sub' (by decide)
  · exact good_sound (a := 787408) (b := 152619) sub' (by decide)
  · exact good_sound (a := 41310) (b := 918176) sub' (by decide)
  · exact good_sound (a := 787392) (b := 152619) sub' (by decide)
  · exact good_sound (a := 41310) (b := 918144) sub' (by decide)
  · exact good_sound (a := 43231) (b := 918272) sub' (by decide)
  · exact good_sound (a := 43231) (b := 918016) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 822228) (b := 152619) sub' (by decide)
  · exact good_sound (a := 824276) (b := 150571) sub' (by decide)
  · exact good_sound (a := 828372) (b := 152619) sub' (by decide)
  · exact good_sound (a := 41302) (b := 934568) sub' (by decide)
  · exact good_sound (a := 820176) (b := 152619) sub' (by decide)
  · exact good_sound (a := 41302) (b := 983720) sub' (by decide)
  · exact good_sound (a := 43231) (b := 918016) sub' (by decide)
  · exact good_sound (a := 43231) (b := 918016) sub' (by decide)
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_s2 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 18 (extend g_s5 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s5 4 8) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 477719) sub' (by decide)
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 360) (b := 463509) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_3
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 464405) sub' (by decide)
  · exact good_sound (a := 488) (b := 461333) sub' (by decide)
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 471573) sub' (by decide)
  · exact good_sound (a := 488) (b := 479765) sub' (by decide)
  · exact good_sound (a := 488) (b := 430613) sub' (by decide)
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 463381) sub' (by decide)
  · exact good_sound (a := 488) (b := 987669) sub' (by decide)

private def g_s6 : Graph := extend g_s2 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 15 (extend g_s6 3 6) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 480) (b := 414219) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 480) (b := 469519) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 15 _ sub' cert_4
  · exact good_sound (a := 352) (b := 411274) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411402) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 37077) (b := 413194) sub' (by decide)
  · exact good_sound (a := 35029) (b := 415242) sub' (by decide)
  · exact good_sound (a := 35029) (b := 402954) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 67797) (b := 443914) sub' (by decide)
  · exact good_sound (a := 35029) (b := 476682) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 35029) (b := 411146) sub' (by decide)
  · exact good_sound (a := 35029) (b := 935434) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 14 (extend g_s2 8 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 411306) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 33108) (b := 411306) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 336) (b := 411306) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 320) (b := 411306) sub' (by decide)
  · exact good_sound (a := 448) (b := 414251) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 14 _ sub' cert_5
  · exact good_sound (a := 35156) (b := 673450) sub' (by decide)
  · exact good_sound (a := 37204) (b := 673450) sub' (by decide)
  · exact good_sound (a := 41300) (b := 673450) sub' (by decide)
  · exact good_sound (a := 49492) (b := 665258) sub' (by decide)
  · exact good_sound (a := 33104) (b := 673450) sub' (by decide)
  · exact good_sound (a := 65872) (b := 673450) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 673450) sub' (by decide)
  · exact good_sound (a := 559445) (b := 411306) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 32980) (b := 404011) sub' (by decide)
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 208) (b := 436783) sub' (by decide)
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 192) (b := 436799) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 35028) (b := 414251) sub' (by decide)
  · exact good_sound (a := 297813) (b := 152746) sub' (by decide)
  · exact good_sound (a := 41172) (b := 414251) sub' (by decide)
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 32976) (b := 414251) sub' (by decide)
  · exact good_sound (a := 297813) (b := 214186) sub' (by decide)
  · exact good_sound (a := 297813) (b := 148650) sub' (by decide)
  · exact good_sound (a := 559957) (b := 410794) sub' (by decide)
  · exact good_sound (a := 297813) (b := 672938) sub' (by decide)

private def g_s7 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 13 (extend g_s7 8 1) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 8 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 12 (extend g_s8 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 11 (extend g_s8 4 8) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 360) (b := 436887) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_8
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 437783) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 440855) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 453143) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 502295) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 436759) sub' (by decide)
  · exact good_sound (a := 488) (b := 961047) sub' (by decide)

private def g_s9 : Graph := extend g_s7 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 9 (extend g_s9 3 6) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 9 _ sub' cert_9
  · exact good_sound (a := 352) (b := 436879) sub' (by decide)
  · exact good_sound (a := 297685) (b := 148746) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 437775) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 440847) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 453135) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 502287) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 961039) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 7 (extend g_s7 8 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 411306) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_6
  · exact good_sound (a := 33108) (b := 404139) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 464) (b := 436783) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 448) (b := 436799) sub' (by decide)
  · exact good_sound (a := 448) (b := 436799) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 7 _ sub' cert_10
  · exact good_sound (a := 35156) (b := 673450) sub' (by decide)
  · exact good_sound (a := 37204) (b := 673450) sub' (by decide)
  · exact good_sound (a := 41300) (b := 673450) sub' (by decide)
  · exact good_sound (a := 49492) (b := 665258) sub' (by decide)
  · exact good_sound (a := 33104) (b := 673450) sub' (by decide)
  · exact good_sound (a := 65872) (b := 673450) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 673450) sub' (by decide)
  · exact good_sound (a := 559445) (b := 411306) sub' (by decide)

private def g_s10 : Graph := extend g_0 5 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 5 (extend g_s10 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 4 (extend g_s10 8 3) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 8 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 2 (extend g_s11 3 6) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_13
  · exact good_sound (a := 352) (b := 436879) sub' (by decide)
  · exact good_sound (a := 297685) (b := 148746) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 437775) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 440847) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 453135) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 502287) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 436751) sub' (by decide)
  · exact good_sound (a := 480) (b := 961039) sub' (by decide)

private def g_s12 : Graph := extend g_s10 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 1 (extend g_s12 12 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 8 (extend g_s12 12 10) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 42462) (b := 659969) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42326) (b := 660137) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_14
  · exact good_sound (a := 42334) (b := 660129) sub' (by decide)
  · exact good_sound (a := 269249) (b := 173118) sub' (by decide)
  · exact good_sound (a := 42334) (b := 660097) sub' (by decide)
  · exact good_sound (a := 269249) (b := 173118) sub' (by decide)
  · exact good_sound (a := 42462) (b := 659969) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_15
  · exact good_sound (a := 42462) (b := 662017) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 50518) (b := 668329) sub' (by decide)
  · exact good_sound (a := 42326) (b := 676521) sub' (by decide)
  · exact good_sound (a := 75094) (b := 692905) sub' (by decide)
  · exact good_sound (a := 42326) (b := 725673) sub' (by decide)
  · exact good_sound (a := 42462) (b := 659969) sub' (by decide)
  · exact good_sound (a := 42462) (b := 397825) sub' (by decide)
  · exact good_sound (a := 42462) (b := 659969) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35157) (b := 411306) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_11
  · exact good_sound (a := 33108) (b := 404139) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_12
  · exact good_sound (a := 336) (b := 436911) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 448) (b := 436799) sub' (by decide)
  · exact good_sound (a := 448) (b := 436799) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 35156) (b := 673450) sub' (by decide)
  · exact good_sound (a := 37204) (b := 673450) sub' (by decide)
  · exact good_sound (a := 41300) (b := 673450) sub' (by decide)
  · exact good_sound (a := 49492) (b := 665258) sub' (by decide)
  · exact good_sound (a := 33104) (b := 673450) sub' (by decide)
  · exact good_sound (a := 65872) (b := 673450) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 297301) (b := 673450) sub' (by decide)
  · exact good_sound (a := 559445) (b := 411306) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 0 (extend g_0 5 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 20, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 297941) (b := 148522) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 297941) (b := 148522) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 297685) (b := 148778) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_16
  · exact good_sound (a := 297941) (b := 148522) sub' (by decide)
  · exact good_sound (a := 299989) (b := 150570) sub' (by decide)
  · exact good_sound (a := 297941) (b := 152618) sub' (by decide)
  · exact good_sound (a := 297941) (b := 140330) sub' (by decide)
  · exact good_sound (a := 297941) (b := 148522) sub' (by decide)
  · exact good_sound (a := 330709) (b := 181290) sub' (by decide)
  · exact good_sound (a := 297941) (b := 214058) sub' (by decide)
  · exact good_sound (a := 297941) (b := 148522) sub' (by decide)
  · exact good_sound (a := 560085) (b := 410666) sub' (by decide)
  · exact good_sound (a := 297941) (b := 672810) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 20, (∀ w ∈ m v, w < 20 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 20, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29261

theorem PEqualNP.Outside.L_lib_29261 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 17], [18, 19], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [9, 10], [0, 10, 19], [0, 10]]
  ∀ M : List (List ℕ), M.length = 20 →
    (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29261.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
