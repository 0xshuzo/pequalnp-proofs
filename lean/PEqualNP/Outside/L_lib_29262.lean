import Mathlib

namespace PEqualNP.Outside.L_lib_29262

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [15, 16], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7, 16], [6, 7], [7, 8], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 8 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 19).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 19) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 19) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 19 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 19 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 8 && closed g a && closed g b &&
    (List.range 19).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 19) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 19) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(7, [65, 182, 133, 183, 69, 70, 71, 0, 0, 185, 186, 187, 136, 137, 77, 78, 79, 80, 0]), (2, [121, 174, 0, 0, 123, 175, 121, 121, 176, 121, 176, 177, 178, 0, 146, 180, 181, 131, 121]), (10, [160, 0, 0, 161, 30, 163, 164, 165, 160, 166, 0, 167, 168, 115, 169, 170, 171, 172, 173]), (18, [0, 149, 94, 150, 96, 189, 98, 98, 0, 153, 154, 155, 156, 103, 157, 158, 190, 59, 0]), (7, [65, 182, 133, 183, 69, 184, 71, 0, 0, 185, 186, 187, 136, 137, 77, 78, 188, 80, 0]), (2, [121, 174, 0, 0, 123, 175, 121, 121, 176, 121, 176, 177, 178, 0, 179, 180, 181, 131, 121]), (10, [160, 0, 0, 161, 162, 163, 164, 165, 160, 166, 0, 167, 168, 115, 169, 170, 171, 172, 173]), (18, [0, 149, 94, 150, 151, 152, 98, 98, 0, 153, 154, 155, 156, 103, 157, 158, 159, 59, 0]), (2, [139, 140, 0, 0, 141, 142, 139, 139, 143, 139, 143, 144, 145, 0, 146, 147, 148, 54, 139]), (7, [65, 132, 133, 68, 69, 70, 71, 0, 0, 134, 73, 135, 136, 137, 138, 78, 79, 80, 0]), (2, [121, 122, 0, 0, 123, 124, 121, 121, 125, 121, 125, 126, 127, 0, 128, 129, 130, 131, 121]), (10, [107, 0, 0, 108, 30, 109, 110, 111, 107, 112, 0, 113, 114, 115, 116, 117, 118, 119, 120]), (18, [0, 93, 94, 95, 96, 97, 98, 98, 0, 99, 100, 101, 102, 103, 104, 105, 106, 56, 0]), (4, [81, 82, 81, 83, 0, 0, 0, 84, 81, 85, 81, 86, 87, 81, 88, 89, 90, 91, 92]), (16, [56, 57, 58, 57, 59, 57, 0, 0, 57, 60, 61, 62, 57, 63, 57, 57, 0, 64, 15]), (7, [65, 66, 67, 68, 69, 70, 71, 0, 0, 72, 73, 74, 75, 76, 77, 78, 79, 80, 0]), (2, [44, 45, 0, 0, 46, 47, 45, 48, 44, 49, 44, 45, 50, 0, 51, 52, 53, 54, 55]), (4, [32, 33, 32, 34, 0, 0, 0, 35, 32, 36, 32, 37, 38, 32, 39, 40, 41, 42, 43]), (13, [19, 20, 19, 0, 0, 21, 22, 23, 19, 24, 19, 25, 26, 0, 27, 28, 29, 30, 31])]]

def leaves : List (List (Nat × Nat)) := [
  [(133210, 9477), (263889, 12550), (133210, 42405), (141382, 66993), (133210, 9605), (133210, 8965), (135258, 11525), (133210, 13573), (133210, 58789), (133210, 42373), (133210, 75141), (263889, 143622), (133210, 271621), (182378, 9493), (263873, 12566), (263873, 2334), (182378, 9621), (182378, 8981), (184426, 11541), (182378, 13589), (263873, 18718), (215146, 42389), (182378, 75157), (263873, 143638), (182378, 271637), (133210, 1285), (133190, 42425), (133206, 58793), (133210, 34213), (133210, 1413), (133702, 58793), (133210, 5381)],
  [(133210, 50597), (133210, 34181), (133210, 66949), (272089, 135430), (133210, 263429), (393408, 120107), (271061, 119082), (394945, 117038), (393408, 107829), (271573, 119594), (271061, 120106), (271061, 117034), (394945, 127274), (271061, 250154), (8917, 381226), (2270, 132865), (220, 132865), (216, 142087), (208, 379695), (32992, 133919), (192, 363327), (2782, 132353), (3290, 140037), (2268, 132865), (4316, 132865), (8408, 132865), (16576, 363327), (32960, 330559), (65728, 133919), (131264, 363327), (180328, 9493), (180328, 13079)],
  [(271045, 4378), (180328, 9621), (180328, 8981), (180328, 11541), (180328, 13589), (271045, 20762), (213096, 42389), (180328, 75157), (271045, 135450), (180328, 271637), (264410, 140549), (270548, 120107), (262360, 140549), (262352, 140549), (295136, 140549), (262336, 101183), (264922, 140549), (265434, 140037), (264408, 140549), (266432, 140549), (270544, 120107), (278736, 140549), (295104, 140549), (327872, 140549), (131160, 1281), (263897, 143622), (131160, 34209), (263873, 143622), (131160, 1409), (131160, 1793), (265945, 143622), (267969, 141574)],
  [(272081, 119086), (131160, 50593), (131160, 34177), (131160, 66945), (394945, 119086), (131160, 263425), (262853, 110906), (131160, 4871), (262869, 127274), (131160, 34213), (131160, 1285), (264901, 127274), (131160, 5381), (131160, 50597), (131160, 34181), (131160, 66949), (393925, 127274), (2266, 140037), (8404, 379691), (2778, 140549), (2264, 144135), (4288, 363327), (8400, 379695), (16592, 142087), (262853, 135450), (272089, 4358), (288457, 135446), (295653, 135450), (163936, 1285), (264901, 135450), (163936, 5381), (279237, 135450)],
  [(196704, 34181), (163936, 66949), (264394, 107829), (262344, 107829), (262352, 124197), (295136, 25877), (264906, 107829), (265418, 107317), (264392, 107829), (266432, 107829), (278720, 107829), (295104, 75061), (327872, 25877), (147536, 1281), (263881, 110902), (263889, 127270), (147536, 34209), (263873, 110902), (147536, 1409), (147536, 1793), (265929, 110902), (267969, 108854), (280257, 110902), (147536, 34177), (147536, 66945), (394945, 110902), (147536, 263425), (147536, 4871), (147536, 34213), (147536, 1285), (264901, 110906), (147536, 5381)],
  [(279237, 110906), (147536, 34181), (147536, 66949), (2250, 369461), (200, 371511), (32992, 19231), (2762, 369973), (3274, 369461), (2248, 373559), (65728, 19231), (295136, 140565), (327872, 140565)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 19 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (19, [])
      decide (v < 19 ∧ (g v).length < 3) && (List.range 19).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 19
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 19) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 19, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 19, w ≠ v → w ∉ g v →
      (∀ u < 19, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 19, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (19, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 17 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 18 (extend g_s1 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 17 (extend g_s1 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 16 (extend g_s1 10 13) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 17

private def g_s3 : Graph := extend g_s2 4 17

private def g_s4 : Graph := extend g_s3 6 8

private def g_s5 : Graph := extend g_s4 8 6

private def g_s6 : Graph := extend g_s5 13 17

private def g_s7 : Graph := extend g_s6 18 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 14 (extend g_s7 14 7) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 393408) (b := 21771) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 394945) (b := 18702) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 149578) (b := 42421) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_3
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 271573) (b := 21258) sub' (by decide)
  · exact good_sound (a := 271061) (b := 21770) sub' (by decide)
  · exact good_sound (a := 271061) (b := 18698) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 394945) (b := 28938) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 182346) (b := 75189) sub' (by decide)
  · exact good_sound (a := 215114) (b := 42421) sub' (by decide)
  · exact good_sound (a := 271061) (b := 151818) sub' (by decide)
  · exact good_sound (a := 411722) (b := 75189) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 264414) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262364) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262360) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262352) (b := 132353) sub' (by decide)
  · exact good_sound (a := 295136) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262336) (b := 133919) sub' (by decide)
  · exact good_sound (a := 262336) (b := 133919) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 264926) (b := 132353) sub' (by decide)
  · exact good_sound (a := 265434) (b := 140037) sub' (by decide)
  · exact good_sound (a := 264412) (b := 132353) sub' (by decide)
  · exact good_sound (a := 266460) (b := 132353) sub' (by decide)
  · exact good_sound (a := 270552) (b := 132353) sub' (by decide)
  · exact good_sound (a := 278736) (b := 132353) sub' (by decide)
  · exact good_sound (a := 295104) (b := 132353) sub' (by decide)
  · exact good_sound (a := 327872) (b := 132353) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne

private theorem node_5 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133210) (b := 9477) sub' (by decide)
  · exact good_sound (a := 394945) (b := 12550) sub' (by decide)
  · exact good_sound (a := 133210) (b := 9477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 133210) (b := 42405) sub' (by decide)
  · exact good_sound (a := 271045) (b := 135450) sub' (by decide)
  · exact good_sound (a := 133210) (b := 9605) sub' (by decide)
  · exact good_sound (a := 133210) (b := 9477) sub' (by decide)
  · exact good_sound (a := 133210) (b := 8965) sub' (by decide)
  · exact good_sound (a := 133210) (b := 9477) sub' (by decide)
  · exact good_sound (a := 135258) (b := 11525) sub' (by decide)
  · exact good_sound (a := 133210) (b := 13573) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 133210) (b := 58789) sub' (by decide)
  · exact good_sound (a := 133210) (b := 42373) sub' (by decide)
  · exact good_sound (a := 133210) (b := 75141) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 133210) (b := 271621) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 314091) (b := 139540) sub' (by decide)
  · exact good_sound (a := 141398) (b := 49576) sub' (by decide)
  · exact good_sound (a := 314095) (b := 131344) sub' (by decide)
  · exact good_sound (a := 133214) (b := 33184) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 133214) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 314603) (b := 140052) sub' (by decide)
  · exact good_sound (a := 264927) (b := 132352) sub' (by decide)
  · exact good_sound (a := 143446) (b := 51624) sub' (by decide)
  · exact good_sound (a := 141398) (b := 53672) sub' (by decide)
  · exact good_sound (a := 314095) (b := 139536) sub' (by decide)
  · exact good_sound (a := 133214) (b := 49568) sub' (by decide)
  · exact good_sound (a := 133214) (b := 33152) sub' (by decide)
  · exact good_sound (a := 133214) (b := 65920) sub' (by decide)
  · exact good_sound (a := 264927) (b := 131328) sub' (by decide)
  · exact good_sound (a := 133214) (b := 262400) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8789) (b := 53674) sub' (by decide)
  · exact good_sound (a := 2142) (b := 132865) sub' (by decide)
  · exact good_sound (a := 92) (b := 132865) sub' (by decide)
  · exact good_sound (a := 88) (b := 132865) sub' (by decide)
  · exact good_sound (a := 80) (b := 52143) sub' (by decide)
  · exact good_sound (a := 32864) (b := 133919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 2654) (b := 132353) sub' (by decide)
  · exact good_sound (a := 9300) (b := 53674) sub' (by decide)
  · exact good_sound (a := 2140) (b := 132353) sub' (by decide)
  · exact good_sound (a := 4188) (b := 132353) sub' (by decide)
  · exact good_sound (a := 8280) (b := 132353) sub' (by decide)
  · exact good_sound (a := 16464) (b := 132353) sub' (by decide)
  · exact good_sound (a := 32832) (b := 132353) sub' (by decide)
  · exact good_sound (a := 65600) (b := 132353) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 270933) (b := 53674) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 182378) (b := 9493) sub' (by decide)
  · exact good_sound (a := 394945) (b := 12566) sub' (by decide)
  · exact good_sound (a := 182378) (b := 9493) sub' (by decide)
  · exact good_sound (a := 394945) (b := 2334) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 182378) (b := 9621) sub' (by decide)
  · exact good_sound (a := 182378) (b := 9493) sub' (by decide)
  · exact good_sound (a := 182378) (b := 8981) sub' (by decide)
  · exact good_sound (a := 182378) (b := 9493) sub' (by decide)
  · exact good_sound (a := 184426) (b := 11541) sub' (by decide)
  · exact good_sound (a := 182378) (b := 13589) sub' (by decide)
  · exact good_sound (a := 182378) (b := 9493) sub' (by decide)
  · exact good_sound (a := 394945) (b := 18718) sub' (by decide)
  · exact good_sound (a := 215146) (b := 42389) sub' (by decide)
  · exact good_sound (a := 182378) (b := 75157) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 182378) (b := 271637) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133214) (b := 1281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141398) (b := 50601) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_0
  · exact good_sound (a := 133214) (b := 34209) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_1
  · exact good_sound (a := 133214) (b := 1409) sub' (by decide)
  · exact good_sound (a := 133214) (b := 1281) sub' (by decide)
  · exact good_sound (a := 133214) (b := 1793) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 143446) (b := 52649) sub' (by decide)
  · exact good_sound (a := 141398) (b := 54697) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_2
  · exact good_sound (a := 133214) (b := 50593) sub' (by decide)
  · exact good_sound (a := 133214) (b := 34177) sub' (by decide)
  · exact good_sound (a := 133214) (b := 66945) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 133214) (b := 263425) sub' (by decide)

private def g_s8 : Graph := extend g_0 17 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 13 (extend g_s8 13 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 13 17

private def g_s10 : Graph := extend g_s9 4 17

private def g_s11 : Graph := extend g_s10 6 8

private def g_s12 : Graph := extend g_s11 12 6

private def g_s13 : Graph := extend g_s12 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 12 (extend g_s13 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 11 (extend g_s13 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 10 (extend g_s13 16 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 9 (extend g_s13 16 18) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 12 _ sub' cert_5
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_6
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 402117) (b := 69946) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271573) (b := 119594) sub' (by decide)
  · exact good_sound (a := 271061) (b := 120106) sub' (by decide)
  · exact good_sound (a := 271061) (b := 117034) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_7
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 271061) (b := 250154) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_8

private theorem node_12 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 264923) (b := 139524) sub' (by decide)
  · exact good_sound (a := 268995) (b := 131352) sub' (by decide)
  · exact good_sound (a := 314095) (b := 131344) sub' (by decide)
  · exact good_sound (a := 131160) (b := 33184) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 131160) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 265435) (b := 140036) sub' (by decide)
  · exact good_sound (a := 264923) (b := 140548) sub' (by decide)
  · exact good_sound (a := 266947) (b := 141572) sub' (by decide)
  · exact good_sound (a := 264923) (b := 143620) sub' (by decide)
  · exact good_sound (a := 264927) (b := 139520) sub' (by decide)
  · exact good_sound (a := 131160) (b := 49568) sub' (by decide)
  · exact good_sound (a := 131160) (b := 33152) sub' (by decide)
  · exact good_sound (a := 131160) (b := 65920) sub' (by decide)
  · exact good_sound (a := 264927) (b := 131328) sub' (by decide)
  · exact good_sound (a := 131160) (b := 262400) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131160) (b := 5379) sub' (by decide)
  · exact good_sound (a := 262877) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 312045) (b := 135442) sub' (by decide)
  · exact good_sound (a := 131160) (b := 37282) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 131160) (b := 4482) sub' (by decide)
  · exact good_sound (a := 262877) (b := 4354) sub' (by decide)
  · exact good_sound (a := 263389) (b := 4866) sub' (by decide)
  · exact good_sound (a := 262877) (b := 5378) sub' (by decide)
  · exact good_sound (a := 262877) (b := 6402) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 262877) (b := 143618) sub' (by decide)
  · exact good_sound (a := 131160) (b := 53666) sub' (by decide)
  · exact good_sound (a := 131160) (b := 37250) sub' (by decide)
  · exact good_sound (a := 131160) (b := 70018) sub' (by decide)
  · exact good_sound (a := 262877) (b := 135426) sub' (by decide)
  · exact good_sound (a := 131160) (b := 266498) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8789) (b := 53674) sub' (by decide)
  · exact good_sound (a := 2138) (b := 140037) sub' (by decide)
  · exact good_sound (a := 8276) (b := 52139) sub' (by decide)
  · exact good_sound (a := 88) (b := 142087) sub' (by decide)
  · exact good_sound (a := 80) (b := 52143) sub' (by decide)
  · exact good_sound (a := 32864) (b := 133919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 2650) (b := 140549) sub' (by decide)
  · exact good_sound (a := 3162) (b := 140037) sub' (by decide)
  · exact good_sound (a := 2136) (b := 140549) sub' (by decide)
  · exact good_sound (a := 4184) (b := 140549) sub' (by decide)
  · exact good_sound (a := 8272) (b := 53674) sub' (by decide)
  · exact good_sound (a := 16464) (b := 140549) sub' (by decide)
  · exact good_sound (a := 32832) (b := 140549) sub' (by decide)
  · exact good_sound (a := 65600) (b := 140549) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 270933) (b := 53674) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 180328) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180328) (b := 13079) sub' (by decide)
  · exact good_sound (a := 180328) (b := 9493) sub' (by decide)
  · exact good_sound (a := 402117) (b := 4378) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 180328) (b := 9621) sub' (by decide)
  · exact good_sound (a := 180328) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180328) (b := 8981) sub' (by decide)
  · exact good_sound (a := 180328) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180328) (b := 11541) sub' (by decide)
  · exact good_sound (a := 180328) (b := 13589) sub' (by decide)
  · exact good_sound (a := 180328) (b := 9493) sub' (by decide)
  · exact good_sound (a := 402117) (b := 20762) sub' (by decide)
  · exact good_sound (a := 213096) (b := 42389) sub' (by decide)
  · exact good_sound (a := 180328) (b := 75157) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 180328) (b := 271637) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131160) (b := 9477) sub' (by decide)
  · exact good_sound (a := 131160) (b := 13063) sub' (by decide)
  · exact good_sound (a := 131160) (b := 9477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 131160) (b := 42405) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_4
  · exact good_sound (a := 131160) (b := 9605) sub' (by decide)
  · exact good_sound (a := 131160) (b := 9477) sub' (by decide)
  · exact good_sound (a := 131160) (b := 8965) sub' (by decide)
  · exact good_sound (a := 131160) (b := 9477) sub' (by decide)
  · exact good_sound (a := 131160) (b := 11525) sub' (by decide)
  · exact good_sound (a := 131160) (b := 13573) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 131160) (b := 58789) sub' (by decide)
  · exact good_sound (a := 131160) (b := 42373) sub' (by decide)
  · exact good_sound (a := 131160) (b := 75141) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 131160) (b := 271621) sub' (by decide)

private def g_s14 : Graph := extend g_0 17 5

private def g_s15 : Graph := extend g_s14 4 17

private def g_s16 : Graph := extend g_s15 6 8

private def g_s17 : Graph := extend g_s16 13 17

private def g_s18 : Graph := extend g_s17 14 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 8 (extend g_s18 10 13) = true := by
  decide +kernel

private def g_s19 : Graph := extend g_s18 10 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 14 (extend g_s19 18 17) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 264414) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262364) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262360) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262352) (b := 132353) sub' (by decide)
  · exact good_sound (a := 295136) (b := 132353) sub' (by decide)
  · exact good_sound (a := 262336) (b := 133919) sub' (by decide)
  · exact good_sound (a := 262336) (b := 133919) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 264926) (b := 132353) sub' (by decide)
  · exact good_sound (a := 265434) (b := 140037) sub' (by decide)
  · exact good_sound (a := 264412) (b := 132353) sub' (by decide)
  · exact good_sound (a := 266460) (b := 132353) sub' (by decide)
  · exact good_sound (a := 270552) (b := 132353) sub' (by decide)
  · exact good_sound (a := 278720) (b := 132353) sub' (by decide)
  · exact good_sound (a := 295104) (b := 132353) sub' (by decide)
  · exact good_sound (a := 327872) (b := 132353) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_10
  · exact absurd rfl hne

private theorem node_18 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163936) (b := 1281) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 263897) (b := 143622) sub' (by decide)
  · exact good_sound (a := 263889) (b := 143622) sub' (by decide)
  · exact good_sound (a := 296673) (b := 143622) sub' (by decide)
  · exact good_sound (a := 263873) (b := 143622) sub' (by decide)
  · exact good_sound (a := 163936) (b := 1409) sub' (by decide)
  · exact good_sound (a := 163936) (b := 1281) sub' (by decide)
  · exact good_sound (a := 163936) (b := 1793) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 265945) (b := 143622) sub' (by decide)
  · exact good_sound (a := 267993) (b := 141574) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_9
  · exact good_sound (a := 280257) (b := 143622) sub' (by decide)
  · exact good_sound (a := 196704) (b := 34177) sub' (by decide)
  · exact good_sound (a := 163936) (b := 66945) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 163936) (b := 263425) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163936) (b := 21771) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 163936) (b := 19215) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_18 deg sub'
  · exact good_sound (a := 163936) (b := 20874) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 271573) (b := 21258) sub' (by decide)
  · exact good_sound (a := 271061) (b := 21770) sub' (by decide)
  · exact good_sound (a := 271061) (b := 18698) sub' (by decide)
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 163936) (b := 28938) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 196704) (b := 53642) sub' (by decide)
  · exact good_sound (a := 163936) (b := 86410) sub' (by decide)
  · exact good_sound (a := 271061) (b := 151818) sub' (by decide)
  · exact good_sound (a := 163936) (b := 282890) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163936) (b := 9477) sub' (by decide)
  · exact good_sound (a := 163936) (b := 13063) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 303845) (b := 135450) sub' (by decide)
  · exact good_sound (a := 271045) (b := 135450) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9605) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9477) sub' (by decide)
  · exact good_sound (a := 163936) (b := 8965) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9477) sub' (by decide)
  · exact good_sound (a := 163936) (b := 11525) sub' (by decide)
  · exact good_sound (a := 163936) (b := 13573) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 320229) (b := 135450) sub' (by decide)
  · exact good_sound (a := 196704) (b := 42373) sub' (by decide)
  · exact good_sound (a := 163936) (b := 75141) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 163936) (b := 271621) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8789) (b := 53674) sub' (by decide)
  · exact good_sound (a := 51306) (b := 140053) sub' (by decide)
  · exact good_sound (a := 8276) (b := 52139) sub' (by decide)
  · exact good_sound (a := 49256) (b := 142103) sub' (by decide)
  · exact good_sound (a := 80) (b := 52143) sub' (by decide)
  · exact good_sound (a := 32864) (b := 133919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 8788) (b := 53674) sub' (by decide)
  · exact good_sound (a := 9300) (b := 53674) sub' (by decide)
  · exact good_sound (a := 10324) (b := 53674) sub' (by decide)
  · exact good_sound (a := 12372) (b := 51626) sub' (by decide)
  · exact good_sound (a := 8272) (b := 53674) sub' (by decide)
  · exact good_sound (a := 49248) (b := 140565) sub' (by decide)
  · exact good_sound (a := 32832) (b := 86442) sub' (by decide)
  · exact good_sound (a := 65600) (b := 53674) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 270933) (b := 86442) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 163936) (b := 9493) sub' (by decide)
  · exact good_sound (a := 163936) (b := 13079) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9493) sub' (by decide)
  · exact good_sound (a := 163936) (b := 2847) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 163936) (b := 9621) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9493) sub' (by decide)
  · exact good_sound (a := 163936) (b := 8981) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9493) sub' (by decide)
  · exact good_sound (a := 163936) (b := 11541) sub' (by decide)
  · exact good_sound (a := 163936) (b := 13589) sub' (by decide)
  · exact good_sound (a := 163936) (b := 9493) sub' (by decide)
  · exact good_sound (a := 163936) (b := 19231) sub' (by decide)
  · exact good_sound (a := 196704) (b := 42389) sub' (by decide)
  · exact good_sound (a := 163936) (b := 75157) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 163936) (b := 271637) sub' (by decide)

private def g_s20 : Graph := extend g_0 17 14

private def g_s21 : Graph := extend g_s20 3 6

private def g_s22 : Graph := extend g_s21 4 14

private def g_s23 : Graph := extend g_s22 12 6

private def g_s24 : Graph := extend g_s23 8 6

private def g_s25 : Graph := extend g_s24 13 14

private def g_s26 : Graph := extend g_s25 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 7 (extend g_s26 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 6 (extend g_s26 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 5 (extend g_s26 16 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 4 (extend g_s26 16 18) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 7 _ sub' cert_11
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_12
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 287429) (b := 102714) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271573) (b := 119594) sub' (by decide)
  · exact good_sound (a := 271061) (b := 120106) sub' (by decide)
  · exact good_sound (a := 271061) (b := 117034) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_13
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 271061) (b := 250154) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_14

private theorem node_25 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 156229) (b := 37306) sub' (by decide)
  · exact good_sound (a := 149578) (b := 42421) sub' (by decide)
  · exact good_sound (a := 155716) (b := 37306) sub' (by decide)
  · exact good_sound (a := 147528) (b := 42421) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 147520) (b := 42421) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 150090) (b := 75189) sub' (by decide)
  · exact good_sound (a := 150602) (b := 74677) sub' (by decide)
  · exact good_sound (a := 149576) (b := 75189) sub' (by decide)
  · exact good_sound (a := 151616) (b := 75189) sub' (by decide)
  · exact good_sound (a := 155712) (b := 70074) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 180288) (b := 75189) sub' (by decide)
  · exact good_sound (a := 213056) (b := 42421) sub' (by decide)
  · exact good_sound (a := 147520) (b := 42421) sub' (by decide)
  · exact good_sound (a := 418373) (b := 70074) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 13063) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 147536) (b := 42405) sub' (by decide)
  · exact good_sound (a := 271045) (b := 20762) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9605) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 8965) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 11525) sub' (by decide)
  · exact good_sound (a := 147536) (b := 13573) sub' (by decide)
  · exact absurd rfl hne
  · exact node_25 deg sub'
  · exact good_sound (a := 147536) (b := 42373) sub' (by decide)
  · exact good_sound (a := 147536) (b := 75141) sub' (by decide)
  · exact good_sound (a := 402117) (b := 20762) sub' (by decide)
  · exact good_sound (a := 147536) (b := 271621) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 264907) (b := 24852) sub' (by decide)
  · exact good_sound (a := 268995) (b := 16664) sub' (by decide)
  · exact good_sound (a := 264911) (b := 16656) sub' (by decide)
  · exact good_sound (a := 147536) (b := 33184) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 147536) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 265419) (b := 25364) sub' (by decide)
  · exact good_sound (a := 264907) (b := 25876) sub' (by decide)
  · exact good_sound (a := 266947) (b := 26900) sub' (by decide)
  · exact good_sound (a := 264907) (b := 28948) sub' (by decide)
  · exact good_sound (a := 264911) (b := 24848) sub' (by decide)
  · exact good_sound (a := 264911) (b := 16656) sub' (by decide)
  · exact good_sound (a := 147536) (b := 33152) sub' (by decide)
  · exact good_sound (a := 147536) (b := 65920) sub' (by decide)
  · exact good_sound (a := 264911) (b := 131328) sub' (by decide)
  · exact good_sound (a := 147536) (b := 262400) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 147536) (b := 5379) sub' (by decide)
  · exact good_sound (a := 262861) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 262861) (b := 20754) sub' (by decide)
  · exact good_sound (a := 147536) (b := 37282) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 147536) (b := 4482) sub' (by decide)
  · exact good_sound (a := 262861) (b := 4354) sub' (by decide)
  · exact good_sound (a := 263373) (b := 4866) sub' (by decide)
  · exact good_sound (a := 262861) (b := 5378) sub' (by decide)
  · exact good_sound (a := 262861) (b := 6402) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 262861) (b := 28946) sub' (by decide)
  · exact good_sound (a := 262861) (b := 20754) sub' (by decide)
  · exact good_sound (a := 147536) (b := 37250) sub' (by decide)
  · exact good_sound (a := 147536) (b := 70018) sub' (by decide)
  · exact good_sound (a := 262861) (b := 135426) sub' (by decide)
  · exact good_sound (a := 147536) (b := 266498) sub' (by decide)

private def g_s27 : Graph := extend g_s21 4 17

private def g_s28 : Graph := extend g_s27 6 8

private def g_s29 : Graph := extend g_s28 12 6

private def g_s30 : Graph := extend g_s29 8 6

private def g_s31 : Graph := extend g_s30 13 17

private def g_s32 : Graph := extend g_s31 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 3 (extend g_s32 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 2 (extend g_s32 16 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 1 (extend g_s32 16 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 0 (extend g_s32 16 18) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_15
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_16
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 402117) (b := 102714) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271573) (b := 119594) sub' (by decide)
  · exact good_sound (a := 271061) (b := 120106) sub' (by decide)
  · exact good_sound (a := 271061) (b := 117034) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_17
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact good_sound (a := 271061) (b := 119082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 271061) (b := 250154) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_18

private theorem node_31 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 156229) (b := 37306) sub' (by decide)
  · exact good_sound (a := 149578) (b := 42421) sub' (by decide)
  · exact good_sound (a := 155716) (b := 37306) sub' (by decide)
  · exact good_sound (a := 147528) (b := 42421) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 147520) (b := 42421) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 271061) (b := 20746) sub' (by decide)
  · exact good_sound (a := 150090) (b := 75189) sub' (by decide)
  · exact good_sound (a := 150602) (b := 74677) sub' (by decide)
  · exact good_sound (a := 149576) (b := 75189) sub' (by decide)
  · exact good_sound (a := 151616) (b := 75189) sub' (by decide)
  · exact good_sound (a := 155712) (b := 70074) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 180288) (b := 75189) sub' (by decide)
  · exact good_sound (a := 213056) (b := 42421) sub' (by decide)
  · exact good_sound (a := 147520) (b := 42421) sub' (by decide)
  · exact good_sound (a := 418373) (b := 70074) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 13063) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 147536) (b := 42405) sub' (by decide)
  · exact good_sound (a := 271045) (b := 135450) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9605) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 8965) sub' (by decide)
  · exact good_sound (a := 147536) (b := 9477) sub' (by decide)
  · exact good_sound (a := 147536) (b := 11525) sub' (by decide)
  · exact good_sound (a := 147536) (b := 13573) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 320229) (b := 135450) sub' (by decide)
  · exact good_sound (a := 147536) (b := 42373) sub' (by decide)
  · exact good_sound (a := 147536) (b := 75141) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 147536) (b := 271621) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 264907) (b := 139540) sub' (by decide)
  · exact good_sound (a := 268995) (b := 131352) sub' (by decide)
  · exact good_sound (a := 264911) (b := 131344) sub' (by decide)
  · exact good_sound (a := 147536) (b := 33184) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 147536) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 265419) (b := 140052) sub' (by decide)
  · exact good_sound (a := 264907) (b := 140564) sub' (by decide)
  · exact good_sound (a := 266947) (b := 141588) sub' (by decide)
  · exact good_sound (a := 264907) (b := 143636) sub' (by decide)
  · exact good_sound (a := 264911) (b := 139536) sub' (by decide)
  · exact good_sound (a := 264911) (b := 147728) sub' (by decide)
  · exact good_sound (a := 147536) (b := 33152) sub' (by decide)
  · exact good_sound (a := 147536) (b := 65920) sub' (by decide)
  · exact good_sound (a := 264911) (b := 131328) sub' (by decide)
  · exact good_sound (a := 147536) (b := 262400) sub' (by decide)

private theorem node_28 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 147536) (b := 5379) sub' (by decide)
  · exact good_sound (a := 262861) (b := 4354) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 262861) (b := 135442) sub' (by decide)
  · exact good_sound (a := 147536) (b := 37282) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 147536) (b := 4482) sub' (by decide)
  · exact good_sound (a := 262861) (b := 4354) sub' (by decide)
  · exact good_sound (a := 263373) (b := 4866) sub' (by decide)
  · exact good_sound (a := 262861) (b := 5378) sub' (by decide)
  · exact good_sound (a := 262861) (b := 6402) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 262861) (b := 143634) sub' (by decide)
  · exact good_sound (a := 262861) (b := 151826) sub' (by decide)
  · exact good_sound (a := 147536) (b := 37250) sub' (by decide)
  · exact good_sound (a := 147536) (b := 70018) sub' (by decide)
  · exact good_sound (a := 262861) (b := 135426) sub' (by decide)
  · exact good_sound (a := 147536) (b := 266498) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8789) (b := 53674) sub' (by decide)
  · exact good_sound (a := 2122) (b := 41909) sub' (by decide)
  · exact good_sound (a := 8276) (b := 52139) sub' (by decide)
  · exact good_sound (a := 72) (b := 43959) sub' (by decide)
  · exact good_sound (a := 80) (b := 52143) sub' (by decide)
  · exact good_sound (a := 32864) (b := 133919) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 2634) (b := 42421) sub' (by decide)
  · exact good_sound (a := 3146) (b := 41909) sub' (by decide)
  · exact good_sound (a := 2120) (b := 42421) sub' (by decide)
  · exact good_sound (a := 4168) (b := 42421) sub' (by decide)
  · exact good_sound (a := 8272) (b := 53674) sub' (by decide)
  · exact good_sound (a := 49248) (b := 140565) sub' (by decide)
  · exact good_sound (a := 32832) (b := 75189) sub' (by decide)
  · exact good_sound (a := 65600) (b := 42421) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 270933) (b := 53674) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 180320) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180320) (b := 13079) sub' (by decide)
  · exact good_sound (a := 180320) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180320) (b := 2847) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 180320) (b := 9621) sub' (by decide)
  · exact good_sound (a := 180320) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180320) (b := 8981) sub' (by decide)
  · exact good_sound (a := 180320) (b := 9493) sub' (by decide)
  · exact good_sound (a := 180320) (b := 11541) sub' (by decide)
  · exact good_sound (a := 180320) (b := 13589) sub' (by decide)
  · exact good_sound (a := 180320) (b := 9493) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 213088) (b := 42389) sub' (by decide)
  · exact good_sound (a := 180320) (b := 75157) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 180320) (b := 271637) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 147536) (b := 5387) sub' (by decide)
  · exact good_sound (a := 271061) (b := 4362) sub' (by decide)
  · exact good_sound (a := 147536) (b := 2831) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 147536) (b := 37290) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 147536) (b := 4490) sub' (by decide)
  · exact good_sound (a := 271061) (b := 4362) sub' (by decide)
  · exact good_sound (a := 271573) (b := 4874) sub' (by decide)
  · exact good_sound (a := 271061) (b := 5386) sub' (by decide)
  · exact good_sound (a := 271061) (b := 2314) sub' (by decide)
  · exact good_sound (a := 271061) (b := 4362) sub' (by decide)
  · exact good_sound (a := 147536) (b := 11023) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 147536) (b := 37258) sub' (by decide)
  · exact good_sound (a := 147536) (b := 70026) sub' (by decide)
  · exact good_sound (a := 271061) (b := 135434) sub' (by decide)
  · exact good_sound (a := 147536) (b := 266506) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 19, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 139861) (b := 53674) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 139348) (b := 53674) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 131152) (b := 53674) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 131136) (b := 53674) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 139860) (b := 53674) sub' (by decide)
  · exact good_sound (a := 140372) (b := 53674) sub' (by decide)
  · exact good_sound (a := 141396) (b := 53674) sub' (by decide)
  · exact good_sound (a := 143444) (b := 51626) sub' (by decide)
  · exact good_sound (a := 139344) (b := 53674) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 163904) (b := 86442) sub' (by decide)
  · exact good_sound (a := 196672) (b := 53674) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 402005) (b := 53674) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 19, (∀ w ∈ m v, w < 19 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 19, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29262

theorem PEqualNP.Outside.L_lib_29262 :
  let N : List (List ℕ) := [[9, 10], [11, 12], [3, 13], [4, 14], [5, 6], [15, 16], [7, 17], [8, 18], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4], [4, 5], [6, 7, 16], [6, 7], [7, 8], [0, 8]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29262.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
