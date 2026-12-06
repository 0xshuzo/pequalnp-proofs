import Mathlib

namespace PEqualNP.Outside.L_lib_29294

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 13 ∧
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
  a.testBit 0 && b.testBit 13 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(9, [210, 211, 210, 212, 210, 210, 210, 210, 210, 0, 0, 210, 213, 212, 210, 214, 215, 212, 210, 216, 0]), (7, [199, 200, 199, 201, 199, 199, 199, 0, 0, 202, 203, 199, 204, 201, 199, 205, 206, 0, 207, 208, 209]), (17, [187, 188, 187, 189, 187, 189, 187, 189, 0, 0, 190, 191, 192, 189, 193, 194, 195, 0, 196, 197, 198]), (5, [174, 175, 174, 176, 174, 0, 0, 0, 177, 178, 179, 174, 180, 176, 174, 181, 182, 183, 184, 185, 186]), (6, [111, 165, 166, 167, 166, 167, 0, 0, 168, 116, 169, 170, 171, 166, 172, 166, 0, 120, 121, 173, 123]), (19, [74, 156, 157, 158, 157, 158, 157, 159, 157, 0, 0, 160, 161, 157, 162, 157, 157, 163, 164, 0, 85]), (16, [60, 148, 149, 150, 149, 150, 149, 0, 0, 64, 151, 152, 153, 149, 154, 149, 0, 70, 71, 155, 73]), (15, [132, 133, 134, 0, 0, 135, 48, 136, 137, 138, 139, 140, 141, 134, 142, 0, 143, 144, 145, 146, 147]), (10, [0, 0, 124, 125, 124, 125, 124, 125, 124, 125, 0, 126, 127, 124, 128, 124, 124, 129, 130, 124, 131]), (6, [111, 112, 111, 113, 111, 114, 0, 0, 115, 116, 117, 111, 118, 113, 111, 119, 0, 120, 121, 122, 123]), (1, [86, 0, 0, 87, 88, 89, 90, 91, 92, 93, 94, 86, 95, 0, 96, 11, 106, 107, 108, 109, 110]), (20, [0, 97, 98, 99, 98, 98, 98, 98, 98, 98, 0, 100, 101, 98, 98, 102, 103, 104, 98, 105, 0]), (19, [74, 75, 74, 76, 76, 77, 76, 78, 76, 0, 0, 79, 80, 76, 81, 82, 76, 83, 84, 0, 85]), (16, [60, 61, 60, 62, 62, 63, 62, 0, 0, 64, 65, 66, 67, 62, 68, 69, 0, 70, 71, 72, 73]), (4, [46, 47, 46, 48, 0, 0, 0, 49, 50, 51, 52, 46, 53, 48, 46, 54, 55, 56, 57, 58, 59]), (1, [34, 0, 0, 35, 19, 36, 21, 37, 23, 38, 25, 34, 39, 0, 40, 41, 42, 43, 31, 44, 45]), (1, [17, 0, 0, 18, 19, 20, 21, 22, 23, 24, 25, 17, 26, 0, 27, 28, 29, 30, 31, 32, 33])]]

def leaves : List (List (Nat × Nat)) := [
  [(2051, 288764), (2059, 305140), (67667, 1221292), (1182371, 632148), (67651, 1221300), (1182339, 632180), (265475, 1221364), (1051139, 304628), (3075, 1352692), (6147, 305140), (18443, 305140), (34819, 288756), (67587, 305140), (1182211, 566772), (265219, 1614836), (526339, 305140), (1050627, 305140), (2051, 1336316), (2059, 1352692), (1184419, 634196), (1184387, 634228), (1053187, 306676), (6147, 1352692), (18443, 1352692), (34819, 1336308), (67587, 1352692), (1184259, 568820), (526339, 1352692), (1052675, 307188), (18453, 272362), (315333, 8218), (315335, 8216)],
  [(1198741, 599402), (1231557, 533786), (1067541, 599402), (1362885, 9242), (315333, 12314), (51221, 599402), (1231557, 599322), (1198613, 599402), (1329685, 599402), (1362885, 533530), (1067029, 599402), (84053, 533930), (315141, 73818), (315143, 73816), (315143, 73848), (1133141, 533930), (1362693, 74842), (317189, 75866), (315141, 77914), (298759, 90200), (116821, 533930), (1264213, 533930), (1395285, 533930), (1362693, 599130), (1132629, 533930), (870741, 140970), (52229, 598362), (52231, 598360), (52231, 598392), (52231, 532984), (54277, 600410), (52229, 602458)],
  [(35847, 614744), (903509, 140970), (52231, 664056), (52231, 860504), (1919317, 140970), (2051, 57348), (2059, 40964), (266227, 40964), (266211, 40964), (266179, 40964), (266115, 40964), (265987, 40964), (3587, 40964), (3075, 40964), (6147, 40964), (18443, 40964), (347477, 1188522), (34827, 1336308), (347479, 1188520), (36875, 1338356), (34827, 1340404), (347479, 1221288), (34827, 1401844), (34827, 1467380), (34827, 1860596), (331651, 40964), (397059, 40964), (265731, 40964), (527875, 40964), (1050627, 40964), (18517, 272298), (380805, 8282)],
  [(380807, 8280), (380807, 8312), (1297029, 533850), (1067605, 533930), (1428357, 9306), (380805, 12378), (51285, 533930), (1198677, 533930), (1329749, 533930), (1428357, 533594), (1067093, 533930), (1182379, 632148), (18455, 272360), (1184427, 634196), (1182379, 636244), (1182379, 615764), (18455, 403432), (1182379, 370004), (18455, 1320936), (51205, 599402), (51207, 8216), (2075, 40964), (315367, 8216), (1231493, 599402), (315143, 8216), (1100293, 599402), (52231, 8216), (4123, 43012), (2075, 45060), (2075, 57348), (380807, 8216), (1231365, 599402)],
  [(1362437, 599402), (1624581, 337258), (1099781, 599402), (282389, 73834), (266155, 106580), (282391, 73832), (1329941, 74858), (268203, 108628), (266155, 110676), (266155, 90196), (1329941, 599146), (19477, 598378), (134827, 631124), (19479, 598376), (19479, 532968), (136875, 633172), (134827, 635220), (134827, 614740), (19479, 664040), (134827, 893268), (348053, 8298), (266155, 41044), (348055, 8296), (1264277, 533866), (1395605, 9322), (268203, 43092), (266155, 45140), (266155, 24660), (1395605, 533610), (18485, 272266), (282581, 8234), (282583, 8232)],
  [(1198805, 533802), (1067573, 533898), (1330133, 9258), (282581, 12330), (282583, 41000), (1198805, 599338), (1198645, 533898), (1329717, 533898), (1330133, 533546), (1067061, 533898), (149749, 9738), (347989, 139434), (347991, 139432), (1395541, 140458), (350037, 141482), (347989, 143530), (364375, 155816), (347991, 172200), (215285, 9738), (1657685, 402602), (1395541, 664746), (1198325, 9738), (18677, 403210), (347989, 8362), (347991, 8360), (1067765, 664842), (1395541, 9386), (347989, 12458), (347991, 41128), (84213, 664842), (1329909, 664842), (1395541, 533674)],
  [(1067253, 664842), (281589, 1057802), (347477, 139946), (347479, 139944), (347477, 144042), (347479, 172712), (347125, 1057802), (347479, 664232)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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

private def g_s1 : Graph := extend g_0 3 0

private def g_s2 : Graph := extend g_s1 13 0

private def g_s3 : Graph := extend g_s2 15 1

private def g_s4 : Graph := extend g_s3 12 13

private def g_s5 : Graph := extend g_s4 19 1

private def g_s6 : Graph := extend g_s5 16 1

private def g_s7 : Graph := extend g_s6 20 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 16 (extend g_s7 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 15 (extend g_s7 10 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_0
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599416) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 84055) (b := 533928) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 84055) (b := 140968) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 15 _ sub' cert_1
  · exact good_sound (a := 51207) (b := 603480) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 34823) (b := 615768) sub' (by decide)
  · exact good_sound (a := 84055) (b := 566696) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 51207) (b := 730456) sub' (by decide)
  · exact good_sound (a := 51207) (b := 337240) sub' (by decide)
  · exact good_sound (a := 51207) (b := 599384) sub' (by decide)
  · exact good_sound (a := 51207) (b := 1647960) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 347477) (b := 1188522) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact good_sound (a := 51207) (b := 1188536) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact good_sound (a := 51207) (b := 1188600) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1581992) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 349525) (b := 1190570) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1192616) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact good_sound (a := 34823) (b := 1204904) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1221288) sub' (by decide)
  · exact good_sound (a := 51207) (b := 1254136) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1188520) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1450664) sub' (by decide)
  · exact good_sound (a := 84055) (b := 1712808) sub' (by decide)
  · exact absurd rfl hne

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 84053) (b := 532906) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 84053) (b := 532906) sub' (by decide)
  · exact good_sound (a := 51207) (b := 73816) sub' (by decide)
  · exact good_sound (a := 51207) (b := 73816) sub' (by decide)
  · exact good_sound (a := 51207) (b := 73848) sub' (by decide)
  · exact good_sound (a := 51207) (b := 73816) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 85589) (b := 532906) sub' (by decide)
  · exact good_sound (a := 85077) (b := 532906) sub' (by decide)
  · exact good_sound (a := 84053) (b := 532906) sub' (by decide)
  · exact good_sound (a := 51207) (b := 77912) sub' (by decide)
  · exact good_sound (a := 51207) (b := 73816) sub' (by decide)
  · exact good_sound (a := 34823) (b := 90200) sub' (by decide)
  · exact good_sound (a := 116821) (b := 532906) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 216661) (b := 532906) sub' (by decide)
  · exact good_sound (a := 347733) (b := 532906) sub' (by decide)
  · exact good_sound (a := 1657429) (b := 271786) sub' (by decide)
  · exact good_sound (a := 1132629) (b := 532906) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 870741) (b := 140970) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 870741) (b := 140970) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598392) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact good_sound (a := 51207) (b := 532984) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 870741) (b := 140970) sub' (by decide)
  · exact good_sound (a := 51207) (b := 602456) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact good_sound (a := 34823) (b := 614744) sub' (by decide)
  · exact good_sound (a := 903509) (b := 140970) sub' (by decide)
  · exact good_sound (a := 51207) (b := 598360) sub' (by decide)
  · exact good_sound (a := 51207) (b := 664056) sub' (by decide)
  · exact good_sound (a := 51207) (b := 860504) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1919317) (b := 140970) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6145) (b := 40966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6153) (b := 40966) sub' (by decide)
  · exact good_sound (a := 270321) (b := 40966) sub' (by decide)
  · exact good_sound (a := 270305) (b := 40966) sub' (by decide)
  · exact good_sound (a := 270273) (b := 40966) sub' (by decide)
  · exact good_sound (a := 270209) (b := 40966) sub' (by decide)
  · exact good_sound (a := 270081) (b := 40966) sub' (by decide)
  · exact good_sound (a := 7681) (b := 40966) sub' (by decide)
  · exact good_sound (a := 7169) (b := 40966) sub' (by decide)
  · exact good_sound (a := 6145) (b := 40966) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 22537) (b := 40966) sub' (by decide)
  · exact good_sound (a := 38921) (b := 288758) sub' (by decide)
  · exact good_sound (a := 335745) (b := 40966) sub' (by decide)
  · exact good_sound (a := 401153) (b := 40966) sub' (by decide)
  · exact good_sound (a := 269825) (b := 40966) sub' (by decide)
  · exact good_sound (a := 531969) (b := 40966) sub' (by decide)
  · exact good_sound (a := 1054721) (b := 40966) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_s2 15 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 13 (extend g_s2 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 12 (extend g_s2 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 10 (extend g_s2 15 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 9 (extend g_s2 15 16) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 51205) (b := 599386) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 51205) (b := 599386) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1231525) (b := 599386) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_2
  · exact good_sound (a := 1231493) (b := 599386) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_3
  · exact good_sound (a := 1100293) (b := 599386) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_4
  · exact good_sound (a := 51205) (b := 599386) sub' (by decide)
  · exact good_sound (a := 55301) (b := 599386) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_5
  · exact good_sound (a := 51205) (b := 599386) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 9 _ sub' cert_6
  · exact good_sound (a := 1231365) (b := 599386) sub' (by decide)
  · exact good_sound (a := 1362437) (b := 599386) sub' (by decide)
  · exact good_sound (a := 1624581) (b := 337242) sub' (by decide)
  · exact good_sound (a := 1099781) (b := 599386) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 18445) (b := 8194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18445) (b := 272370) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272354) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272322) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272258) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272130) sub' (by decide)
  · exact good_sound (a := 18445) (b := 9730) sub' (by decide)
  · exact good_sound (a := 18445) (b := 9218) sub' (by decide)
  · exact good_sound (a := 20493) (b := 10242) sub' (by decide)
  · exact good_sound (a := 18445) (b := 12290) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34829) (b := 288754) sub' (by decide)
  · exact good_sound (a := 18445) (b := 305138) sub' (by decide)
  · exact good_sound (a := 18445) (b := 337794) sub' (by decide)
  · exact good_sound (a := 18445) (b := 403202) sub' (by decide)
  · exact good_sound (a := 18445) (b := 271874) sub' (by decide)
  · exact good_sound (a := 18445) (b := 534018) sub' (by decide)
  · exact good_sound (a := 18445) (b := 1057794) sub' (by decide)

private def g_s8 : Graph := extend g_0 3 2

private def g_s9 : Graph := extend g_s8 1 3

private def g_s10 : Graph := extend g_s9 12 13

private def g_s11 : Graph := extend g_s10 13 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 8 (extend g_s11 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 7 (extend g_s11 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 6 (extend g_s11 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 5 (extend g_s11 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 4 (extend g_s11 4 16) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18453) (b := 272362) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_7
  · exact good_sound (a := 266219) (b := 40980) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1198741) (b := 599402) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_9
  · exact good_sound (a := 1067541) (b := 599402) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_10
  · exact good_sound (a := 268267) (b := 43028) sub' (by decide)
  · exact good_sound (a := 266219) (b := 45076) sub' (by decide)
  · exact good_sound (a := 266219) (b := 40980) sub' (by decide)
  · exact good_sound (a := 266219) (b := 24596) sub' (by decide)
  · exact good_sound (a := 266219) (b := 40980) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_11
  · exact good_sound (a := 1198613) (b := 599402) sub' (by decide)
  · exact good_sound (a := 1329685) (b := 599402) sub' (by decide)
  · exact good_sound (a := 1591829) (b := 337258) sub' (by decide)
  · exact good_sound (a := 1067029) (b := 599402) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_11 deg sub'
  · exact good_sound (a := 18445) (b := 8194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18445) (b := 272370) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272354) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272322) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272258) sub' (by decide)
  · exact good_sound (a := 18445) (b := 272130) sub' (by decide)
  · exact good_sound (a := 18445) (b := 9730) sub' (by decide)
  · exact good_sound (a := 18445) (b := 9218) sub' (by decide)
  · exact good_sound (a := 20493) (b := 10242) sub' (by decide)
  · exact good_sound (a := 18447) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34829) (b := 288754) sub' (by decide)
  · exact good_sound (a := 18445) (b := 305138) sub' (by decide)
  · exact good_sound (a := 18445) (b := 337794) sub' (by decide)
  · exact good_sound (a := 18445) (b := 403202) sub' (by decide)
  · exact good_sound (a := 18445) (b := 271874) sub' (by decide)
  · exact good_sound (a := 18445) (b := 534018) sub' (by decide)
  · exact good_sound (a := 18445) (b := 1057794) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6145) (b := 632150) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1186473) (b := 632150) sub' (by decide)
  · exact good_sound (a := 270321) (b := 40972) sub' (by decide)
  · exact good_sound (a := 1186465) (b := 632150) sub' (by decide)
  · exact good_sound (a := 270273) (b := 40972) sub' (by decide)
  · exact good_sound (a := 1186433) (b := 632150) sub' (by decide)
  · exact good_sound (a := 270081) (b := 40972) sub' (by decide)
  · exact good_sound (a := 1055233) (b := 632150) sub' (by decide)
  · exact good_sound (a := 7169) (b := 40972) sub' (by decide)
  · exact good_sound (a := 6145) (b := 632150) sub' (by decide)
  · exact absurd rfl hne
  · exact node_10 deg sub'
  · exact good_sound (a := 1202857) (b := 632150) sub' (by decide)
  · exact good_sound (a := 1219241) (b := 615766) sub' (by decide)
  · exact good_sound (a := 335745) (b := 40972) sub' (by decide)
  · exact good_sound (a := 1186305) (b := 632150) sub' (by decide)
  · exact good_sound (a := 1317377) (b := 632150) sub' (by decide)
  · exact good_sound (a := 1579521) (b := 370006) sub' (by decide)
  · exact good_sound (a := 1054721) (b := 632150) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 24588) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 266227) (b := 40972) sub' (by decide)
  · exact good_sound (a := 266211) (b := 40972) sub' (by decide)
  · exact good_sound (a := 266179) (b := 40972) sub' (by decide)
  · exact good_sound (a := 266115) (b := 40972) sub' (by decide)
  · exact good_sound (a := 265987) (b := 40972) sub' (by decide)
  · exact good_sound (a := 3587) (b := 40972) sub' (by decide)
  · exact good_sound (a := 3075) (b := 40972) sub' (by decide)
  · exact good_sound (a := 2051) (b := 24588) sub' (by decide)
  · exact good_sound (a := 6147) (b := 40972) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 282611) (b := 40972) sub' (by decide)
  · exact good_sound (a := 298995) (b := 24588) sub' (by decide)
  · exact good_sound (a := 331651) (b := 40972) sub' (by decide)
  · exact good_sound (a := 397059) (b := 40972) sub' (by decide)
  · exact good_sound (a := 265731) (b := 40972) sub' (by decide)
  · exact good_sound (a := 527875) (b := 40972) sub' (by decide)
  · exact good_sound (a := 1050627) (b := 40972) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 3 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 2 (extend g_0 3 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 1 (extend g_0 3 17) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 0 (extend g_0 3 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 282613) (b := 8202) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1198773) (b := 599370) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_12
  · exact good_sound (a := 1198837) (b := 533770) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_13
  · exact good_sound (a := 1330165) (b := 9226) sub' (by decide)
  · exact good_sound (a := 284661) (b := 10250) sub' (by decide)
  · exact good_sound (a := 282613) (b := 12298) sub' (by decide)
  · exact good_sound (a := 282615) (b := 8200) sub' (by decide)
  · exact good_sound (a := 298999) (b := 24584) sub' (by decide)
  · exact good_sound (a := 282615) (b := 40968) sub' (by decide)
  · exact good_sound (a := 1198837) (b := 599306) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_14
  · exact good_sound (a := 1592309) (b := 271370) sub' (by decide)
  · exact good_sound (a := 1330165) (b := 533514) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_15

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29294

theorem PEqualNP.Outside.L_lib_29294 :
  let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 17], [18, 19], [10, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [7, 8], [8, 9], [9, 10, 19], [9, 10], [0, 10]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29294.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
