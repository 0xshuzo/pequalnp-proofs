import Mathlib

namespace PEqualNP.Outside.L_lib_29129

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 10 ∧ q 0 = 12 ∧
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
  a.testBit 10 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 10 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [0, 180, 82, 181, 182, 183, 0, 84, 85, 184, 182, 185, 186, 187, 0]), (2, [174, 175, 0, 0, 176, 112, 177, 174, 174, 178, 0, 179, 174, 174, 106]), (7, [161, 0, 162, 163, 161, 161, 161, 0, 0, 3, 161, 171, 172, 172, 173]), (9, [164, 0, 0, 165, 164, 166, 164, 167, 168, 0, 164, 169, 168, 168, 170]), (0, [0, 0, 153, 154, 155, 155, 155, 0, 156, 157, 155, 158, 159, 159, 160]), (9, [148, 0, 0, 149, 148, 148, 148, 148, 148, 0, 148, 150, 151, 151, 152]), (6, [0, 81, 82, 83, 83, 83, 0, 84, 85, 86, 83, 87, 146, 147, 0]), (6, [0, 8, 82, 143, 143, 143, 0, 84, 85, 144, 143, 145, 146, 147, 0]), (9, [135, 0, 0, 136, 137, 138, 139, 135, 135, 0, 140, 141, 135, 135, 142]), (6, [0, 125, 126, 127, 128, 128, 0, 129, 130, 131, 128, 132, 133, 134, 0]), (5, [108, 109, 110, 11, 118, 0, 0, 119, 120, 121, 118, 122, 0, 123, 124]), (2, [68, 68, 0, 0, 111, 112, 68, 113, 114, 115, 0, 116, 68, 117, 101]), (6, [0, 81, 82, 83, 83, 83, 0, 84, 85, 86, 83, 87, 14, 13, 0]), (5, [98, 99, 100, 101, 101, 0, 0, 102, 103, 104, 101, 105, 0, 106, 107]), (5, [88, 89, 90, 91, 91, 0, 0, 92, 93, 94, 91, 95, 0, 96, 97]), (11, [61, 62, 63, 64, 0, 0, 16, 75, 76, 77, 64, 0, 78, 79, 80]), (5, [65, 66, 67, 68, 68, 0, 0, 69, 70, 71, 68, 72, 0, 73, 74]), (1, [56, 0, 0, 0, 33, 57, 33, 58, 59, 45, 33, 60, 56, 56, 33]), (1, [41, 0, 0, 0, 33, 42, 33, 43, 44, 45, 33, 19, 54, 55, 33]), (3, [46, 47, 48, 0, 0, 49, 50, 46, 46, 51, 52, 0, 46, 46, 53]), (1, [32, 0, 0, 0, 33, 34, 32, 35, 36, 37, 33, 38, 32, 39, 40]), (14, [0, 0, 22, 23, 24, 25, 26, 27, 28, 29, 24, 30, 26, 31, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(17492, 14379), (1046, 22632), (17488, 14765), (1050, 20576), (1050, 20544), (17876, 14379), (17748, 14379), (18004, 14379), (1050, 22624), (1050, 28736), (1048, 4163), (17490, 14765), (1048, 4195), (1048, 4291), (1048, 4931), (1048, 4675), (1048, 6243), (1048, 12355), (1048, 20547), (3096, 4163), (3096, 20578), (3096, 20674), (3096, 21314), (18002, 14765), (19570, 12685), (3088, 20554), (1036, 6227), (19538, 12717), (3088, 4557), (19570, 13197), (1032, 6227), (3088, 29069)],
  [(3096, 20546), (3096, 28738), (17528, 12291), (17496, 12323), (17528, 12419), (17528, 13059), (17496, 14371), (3083, 20576), (3082, 20576), (3084, 20576), (3080, 20576), (1461, 22602), (1082, 4549), (1076, 6219), (1080, 4167), (1460, 22602), (1332, 22602), (1594, 4549), (3128, 4549), (9653, 22602), (17464, 4549), (3210, 20576), (3340, 20576), (3594, 20576), (17520, 14733), (11275, 20576), (19466, 4549), (1146, 29061), (1108, 14379), (1144, 28679), (1492, 14379), (1364, 14379)],
  [(1658, 29061), (3192, 29061), (1083, 4160), (1082, 4160), (1084, 4160), (1080, 4160), (1210, 4160), (1340, 4160), (1594, 29061), (3128, 29061), (9272, 4160), (17464, 4160), (1083, 12352), (1082, 20933), (1084, 12352), (1080, 20551), (1210, 12352), (1340, 12352), (1594, 12352), (3128, 12352), (9272, 20933), (17464, 12352), (1461, 20554), (3122, 4557), (1076, 4171), (17482, 12693), (17498, 12709), (1080, 4295), (1080, 4423), (1080, 4679), (17498, 14757), (1080, 12359)],
  [(1072, 4175), (1460, 20554), (1332, 20554), (3634, 4557), (3120, 4557), (9653, 20554), (19506, 4557), (3186, 29069), (1140, 28683), (1112, 14371), (1136, 28687), (1524, 28683), (1396, 28683), (3698, 29069), (17419, 6224), (17419, 4160), (17419, 12352), (1146, 13185), (1110, 15273), (3178, 13201), (1114, 13217), (17466, 5057), (18361, 4166), (1114, 15265), (1146, 29569), (1144, 12295), (1620, 14379), (3192, 12295), (17467, 4160), (17467, 12352), (2033, 14348), (17526, 15241)],
  [(17530, 15233), (17530, 13185), (18417, 14348), (1141, 14474), (17526, 14345), (1137, 14478), (1397, 14474), (1653, 14474), (17530, 14337), (17530, 12289), (17521, 14732), (1265, 14604), (1269, 15114), (17526, 14473), (1777, 14604), (1143, 15112), (1115, 13088), (1147, 13184), (1147, 13056), (1147, 15104), (1147, 29440), (17530, 14465), (17530, 12417), (17649, 14604), (17530, 12677), (9272, 4167), (19562, 12693), (9272, 4549), (17530, 13189), (17530, 14725), (17813, 6250), (17431, 6248)],
  [(1104, 14383), (17435, 4192), (17813, 6762), (17435, 6240), (17435, 4160), (17435, 12352)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 22 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 22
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 21 (extend g_0 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 20 (extend g_0 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 18 (extend g_0 4 11) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 4 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 17 (extend g_s1 14 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 14 5

private def g_s3 : Graph := extend g_s2 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 15 (extend g_s3 2 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 12 (extend g_s4 13 10) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1493) (b := 14378) sub' (by decide)
  · exact good_sound (a := 1115) (b := 28708) sub' (by decide)
  · exact good_sound (a := 1111) (b := 14376) sub' (by decide)
  · exact good_sound (a := 3179) (b := 12304) sub' (by decide)
  · exact good_sound (a := 1115) (b := 12320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 29092) sub' (by decide)
  · exact good_sound (a := 1115) (b := 28964) sub' (by decide)
  · exact good_sound (a := 1115) (b := 29220) sub' (by decide)
  · exact sound deg 3 12 _ sub' cert_5
  · exact good_sound (a := 1115) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1147) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1115) (b := 28704) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17528) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17528) (b := 12295) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19560) (b := 12693) sub' (by decide)
  · exact good_sound (a := 17498) (b := 12709) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_4
  · exact good_sound (a := 17528) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17528) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17528) (b := 13189) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 14757) sub' (by decide)
  · exact good_sound (a := 17528) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17528) (b := 12677) sub' (by decide)
  · exact node_4 deg sub'

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1031) (b := 20576) sub' (by decide)
  · exact good_sound (a := 1030) (b := 20576) sub' (by decide)
  · exact good_sound (a := 1028) (b := 4187) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17504) (b := 12701) sub' (by decide)
  · exact good_sound (a := 17504) (b := 12701) sub' (by decide)
  · exact good_sound (a := 1158) (b := 20576) sub' (by decide)
  · exact good_sound (a := 1284) (b := 20576) sub' (by decide)
  · exact good_sound (a := 1542) (b := 20576) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19552) (b := 12701) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 9223) (b := 20576) sub' (by decide)
  · exact good_sound (a := 17504) (b := 12701) sub' (by decide)

private def g_s5 : Graph := extend g_s1 14 11

private def g_s6 : Graph := extend g_s5 1 11

private def g_s7 : Graph := extend g_s6 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 10 (extend g_s7 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 9 (extend g_s7 3 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1035) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1034) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1036) (b := 6227) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19538) (b := 12717) sub' (by decide)
  · exact sound deg 3 10 _ sub' cert_6
  · exact good_sound (a := 1162) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1292) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1546) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1032) (b := 6227) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19570) (b := 12685) sub' (by decide)
  · exact good_sound (a := 9227) (b := 22608) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_7

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1031) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1030) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1028) (b := 4187) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19554) (b := 12701) sub' (by decide)
  · exact good_sound (a := 19554) (b := 12701) sub' (by decide)
  · exact good_sound (a := 1158) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1284) (b := 22608) sub' (by decide)
  · exact good_sound (a := 1542) (b := 22608) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19552) (b := 12701) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 9223) (b := 22608) sub' (by decide)
  · exact good_sound (a := 19554) (b := 12701) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 19576) (b := 12291) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17490) (b := 14765) sub' (by decide)
  · exact good_sound (a := 19544) (b := 12323) sub' (by decide)
  · exact good_sound (a := 17490) (b := 14765) sub' (by decide)
  · exact good_sound (a := 19576) (b := 12419) sub' (by decide)
  · exact good_sound (a := 19576) (b := 13059) sub' (by decide)
  · exact good_sound (a := 18002) (b := 14765) sub' (by decide)
  · exact good_sound (a := 17490) (b := 14765) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 19576) (b := 12291) sub' (by decide)
  · exact good_sound (a := 19576) (b := 12291) sub' (by decide)
  · exact good_sound (a := 17490) (b := 14765) sub' (by decide)

private def g_s8 : Graph := extend g_s1 14 12

private def g_s9 : Graph := extend g_s8 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 7 (extend g_s9 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 6 (extend g_s9 2 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_8
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19562) (b := 12693) sub' (by decide)
  · exact good_sound (a := 17498) (b := 12709) sub' (by decide)
  · exact good_sound (a := 17466) (b := 4549) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 13189) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 14757) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_9

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1083) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1082) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1084) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1080) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1080) (b := 20544) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1210) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1340) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1594) (b := 20544) sub' (by decide)
  · exact good_sound (a := 1080) (b := 20544) sub' (by decide)
  · exact good_sound (a := 3128) (b := 20544) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9275) (b := 20544) sub' (by decide)
  · exact node_9 deg sub'

private def g_s10 : Graph := extend g_s1 14 13

private def g_s11 : Graph := extend g_s10 12 10

private def g_s12 : Graph := extend g_s11 5 13

private def g_s13 : Graph := extend g_s12 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 5 (extend g_s13 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 4 (extend g_s13 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 2 (extend g_s13 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 1 (extend g_s13 13 10) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1525) (b := 14346) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_10
  · exact good_sound (a := 1143) (b := 14344) sub' (by decide)
  · exact good_sound (a := 3179) (b := 12304) sub' (by decide)
  · exact good_sound (a := 1115) (b := 12320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_11
  · exact sound deg 3 2 _ sub' cert_12
  · exact good_sound (a := 1525) (b := 14858) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_13
  · exact good_sound (a := 1147) (b := 14336) sub' (by decide)
  · exact good_sound (a := 1147) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1147) (b := 28672) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3083) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3082) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3084) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3080) (b := 28736) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9653) (b := 22602) sub' (by decide)
  · exact good_sound (a := 3210) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3340) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3594) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3080) (b := 28736) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9653) (b := 22602) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 9653) (b := 22602) sub' (by decide)

private def g_s14 : Graph := extend g_s11 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 7 (extend g_s14 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 6 (extend g_s14 2 14) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact sound deg 3 7 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 19562) (b := 12693) sub' (by decide)
  · exact good_sound (a := 17498) (b := 12709) sub' (by decide)
  · exact good_sound (a := 17466) (b := 4549) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 13189) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17498) (b := 14757) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact good_sound (a := 17530) (b := 12677) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_15

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1083) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1082) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1084) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1080) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1080) (b := 28736) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1210) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1340) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1594) (b := 28736) sub' (by decide)
  · exact good_sound (a := 1080) (b := 28736) sub' (by decide)
  · exact good_sound (a := 3128) (b := 28736) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact node_14 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25680) (b := 6573) sub' (by decide)
  · exact good_sound (a := 1493) (b := 6186) sub' (by decide)
  · exact good_sound (a := 25680) (b := 6188) sub' (by decide)
  · exact good_sound (a := 1111) (b := 6184) sub' (by decide)
  · exact good_sound (a := 3179) (b := 4112) sub' (by decide)
  · exact good_sound (a := 1115) (b := 4128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25680) (b := 6572) sub' (by decide)
  · exact good_sound (a := 25680) (b := 6444) sub' (by decide)
  · exact good_sound (a := 25680) (b := 6700) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 1115) (b := 6176) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1493) (b := 22570) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17492) (b := 14379) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_3
  · exact good_sound (a := 17488) (b := 14765) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 17488) (b := 14765) sub' (by decide)
  · exact good_sound (a := 17876) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17748) (b := 14379) sub' (by decide)
  · exact good_sound (a := 18004) (b := 14379) sub' (by decide)
  · exact good_sound (a := 17488) (b := 14765) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_8 deg sub'
  · exact node_10 deg sub'
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 0 (extend g_0 4 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1429) (b := 22634) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_0
  · exact good_sound (a := 1044) (b := 6251) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1428) (b := 22634) sub' (by decide)
  · exact good_sound (a := 1300) (b := 22634) sub' (by decide)
  · exact good_sound (a := 1556) (b := 22634) sub' (by decide)
  · exact good_sound (a := 1040) (b := 6255) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_2
  · exact node_1 deg sub'
  · exact good_sound (a := 9621) (b := 22634) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29129

theorem PEqualNP.Outside.L_lib_29129 :
  let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [6, 13], [0, 6], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 10 ∧ q 0 = 12 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29129.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
