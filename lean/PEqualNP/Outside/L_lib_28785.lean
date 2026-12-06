import Mathlib

namespace PEqualNP.Outside.L_lib_28785

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 5], [3, 9], [1, 7], [4, 10], [0, 2], [2, 6], [1, 2], [1, 8], [1, 3], [3, 4], [4, 11], [0, 4]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 12).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 12) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 12) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 12 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 12 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 12).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 12) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 12) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(10, [1, 259, 134, 259, 0, 260, 261, 135, 136, 143, 0, 0]), (4, [0, 250, 0, 70, 0, 251, 252, 3, 2, 250, 258, 94]), (7, [80, 0, 80, 256, 123, 83, 84, 0, 0, 124, 257, 87]), (2, [71, 0, 0, 253, 119, 74, 75, 0, 254, 120, 255, 79]), (9, [233, 239, 5, 0, 0, 246, 247, 159, 173, 0, 248, 249]), (4, [0, 240, 0, 69, 0, 241, 242, 7, 6, 240, 88, 228]), (7, [80, 0, 80, 245, 123, 83, 84, 0, 0, 124, 86, 87]), (2, [71, 0, 0, 243, 119, 74, 75, 0, 244, 120, 78, 79]), (9, [233, 214, 9, 0, 0, 216, 217, 158, 172, 0, 237, 238]), (4, [0, 234, 0, 115, 0, 235, 236, 29, 28, 234, 130, 141]), (10, [94, 133, 134, 133, 0, 97, 227, 135, 136, 11, 0, 0]), (8, [137, 0, 137, 0, 138, 139, 140, 137, 0, 223, 12, 143]), (3, [228, 229, 228, 0, 0, 230, 231, 228, 228, 131, 0, 232]), (3, [88, 125, 88, 0, 0, 90, 226, 88, 88, 14, 0, 93]), (8, [126, 0, 126, 0, 127, 128, 129, 126, 0, 223, 131, 132]), (7, [80, 0, 80, 81, 202, 83, 84, 0, 0, 225, 86, 87]), (2, [71, 0, 0, 72, 200, 74, 75, 0, 76, 224, 78, 79]), (8, [64, 0, 64, 0, 198, 66, 222, 64, 0, 223, 69, 70]), (9, [213, 214, 215, 0, 0, 216, 217, 218, 219, 0, 220, 221]), (10, [94, 207, 208, 207, 0, 97, 209, 210, 211, 212, 0, 0]), (3, [88, 204, 88, 0, 0, 90, 205, 88, 88, 206, 0, 93]), (7, [80, 0, 80, 81, 202, 83, 84, 0, 0, 203, 86, 87]), (2, [71, 0, 0, 72, 200, 74, 75, 0, 76, 201, 78, 79]), (8, [64, 0, 64, 0, 198, 66, 104, 64, 0, 199, 69, 70]), (10, [182, 133, 134, 133, 0, 196, 197, 135, 136, 182, 0, 0]), (3, [177, 125, 178, 0, 0, 194, 195, 179, 180, 177, 0, 181]), (10, [94, 133, 134, 133, 0, 196, 197, 135, 136, 47, 0, 0]), (3, [88, 125, 88, 0, 0, 194, 195, 88, 88, 49, 0, 93]), (7, [80, 0, 80, 81, 123, 83, 84, 0, 0, 124, 86, 87]), (2, [71, 0, 0, 72, 119, 74, 75, 0, 76, 120, 78, 79]), (8, [64, 0, 64, 0, 114, 156, 157, 64, 0, 115, 69, 70]), (10, [182, 133, 134, 133, 0, 193, 182, 135, 136, 182, 0, 0])],
    [(3, [177, 125, 178, 0, 0, 192, 177, 179, 180, 177, 0, 181]), (10, [94, 133, 134, 133, 0, 193, 98, 135, 136, 47, 0, 0]), (3, [88, 125, 88, 0, 0, 192, 91, 88, 88, 49, 0, 93]), (10, [94, 95, 96, 95, 0, 191, 98, 99, 100, 101, 0, 0]), (3, [88, 89, 88, 0, 0, 190, 91, 88, 88, 92, 0, 93]), (11, [0, 183, 184, 183, 0, 185, 186, 187, 188, 189, 183, 0]), (10, [182, 133, 134, 133, 0, 182, 182, 135, 136, 182, 0, 0]), (3, [177, 125, 178, 0, 0, 177, 177, 179, 180, 177, 0, 181]), (7, [163, 0, 163, 164, 165, 166, 167, 0, 0, 41, 175, 176]), (11, [0, 168, 111, 168, 0, 169, 170, 112, 171, 42, 168, 0]), (8, [155, 0, 155, 0, 114, 156, 157, 155, 0, 172, 173, 174]), (2, [144, 0, 0, 145, 146, 147, 148, 0, 149, 44, 161, 162]), (11, [0, 150, 111, 150, 0, 151, 152, 153, 154, 45, 150, 0]), (8, [155, 0, 155, 0, 114, 156, 157, 155, 0, 158, 159, 160]), (10, [94, 133, 134, 133, 0, 97, 98, 135, 136, 47, 0, 0]), (8, [137, 0, 137, 0, 138, 139, 140, 137, 0, 141, 142, 143]), (3, [88, 125, 88, 0, 0, 90, 91, 88, 88, 49, 0, 93]), (8, [126, 0, 126, 0, 127, 128, 129, 126, 0, 130, 131, 132]), (7, [80, 0, 80, 81, 51, 83, 84, 0, 0, 124, 86, 87]), (11, [0, 121, 111, 121, 0, 82, 108, 112, 122, 123, 121, 0]), (2, [71, 0, 0, 72, 53, 74, 75, 0, 76, 120, 78, 79]), (11, [0, 116, 111, 116, 0, 73, 106, 117, 118, 119, 116, 0]), (8, [64, 0, 64, 0, 55, 66, 104, 64, 0, 115, 69, 70]), (11, [0, 110, 111, 110, 0, 65, 102, 112, 113, 114, 110, 0]), (7, [80, 0, 80, 81, 108, 83, 84, 0, 0, 109, 86, 87]), (2, [71, 0, 0, 72, 106, 74, 75, 0, 76, 107, 78, 79]), (8, [64, 0, 64, 0, 102, 103, 104, 64, 0, 105, 69, 70]), (10, [94, 95, 96, 95, 0, 97, 98, 99, 100, 101, 0, 0]), (3, [88, 89, 88, 0, 0, 90, 91, 88, 88, 92, 0, 93]), (7, [80, 0, 80, 81, 82, 83, 84, 0, 0, 85, 86, 87]), (2, [71, 0, 0, 72, 73, 74, 75, 0, 76, 77, 78, 79]), (8, [64, 0, 64, 0, 65, 66, 67, 64, 0, 68, 69, 70])]]

def leaves : List (List (Nat × Nat)) := [
  [(389, 26), (405, 3114), (421, 26), (453, 3114), (901, 3114), (3461, 26), (2437, 26), (5, 154), (3085, 658), (21, 3114), (37, 154), (69, 154), (3341, 658), (517, 3114), (3077, 658), (2053, 658), (133, 282), (3213, 786), (149, 3114), (165, 282), (197, 282), (645, 3114), (3205, 786), (2181, 786), (397, 1554), (113, 10), (429, 1554), (461, 1554), (113, 522), (2445, 1554), (1421, 2578), (113, 1034)],
  [(113, 1038), (1453, 2578), (1485, 2578), (113, 1162), (113, 1290), (113, 1546), (405, 3146), (421, 3146), (453, 26), (901, 3146), (21, 3146), (517, 3146), (149, 3146), (645, 3146), (405, 3082), (625, 3086), (625, 3210), (625, 3338), (405, 3594), (901, 26), (21, 3082), (21, 3210), (21, 3338), (21, 3594), (517, 154), (149, 3082), (149, 3338), (149, 3594), (645, 282), (625, 10), (389, 1050), (405, 522)],
  [(421, 522), (453, 522), (901, 1050), (1429, 522), (2437, 522), (625, 1034), (625, 1038), (625, 1162), (625, 1290), (389, 2074), (405, 1546), (421, 1546), (453, 1546), (901, 2074), (1925, 2074), (2437, 1546), (5, 642), (29, 642), (21, 642), (37, 642), (69, 642), (285, 642), (533, 3082), (533, 3114), (533, 3146), (533, 3210), (533, 3338), (389, 3594), (421, 3594), (453, 3594), (993, 30), (4065, 30)],
  [(3041, 30), (1045, 642), (2053, 642), (133, 770), (157, 770), (149, 770), (165, 770), (197, 770), (661, 3082), (661, 3114), (661, 3146), (661, 3338), (865, 30), (3937, 30), (2913, 30), (1173, 770), (2181, 770), (617, 1046), (625, 14), (1001, 1046), (873, 1046), (2665, 1046), (1641, 2070), (17, 3082), (17, 3086), (17, 3114), (17, 3146), (17, 3210), (17, 3338), (17, 3594), (81, 42), (81, 1066)],
  [(593, 42), (593, 1066), (529, 42), (529, 74), (529, 1066), (529, 1098), (405, 3178), (901, 3178), (21, 3178), (517, 3178), (149, 3178), (645, 3178), (49, 10), (49, 74), (49, 522), (49, 1034), (49, 1038), (49, 1098), (49, 1162), (49, 1290), (49, 1546), (545, 30), (413, 514), (113, 518), (413, 546), (413, 578), (113, 642), (113, 770), (413, 3618), (413, 2594), (453, 3626), (917, 3178)],
  [(533, 3178), (661, 3178), (561, 74), (561, 1098), (397, 2578), (1429, 10), (1429, 106), (1429, 74), (1429, 2154), (609, 30), (3469, 530), (3469, 562), (3469, 594), (413, 3586), (413, 2562), (397, 514), (397, 530), (397, 562), (397, 594), (13, 658), (269, 658), (141, 786), (397, 546), (397, 578), (397, 3586), (397, 2562), (1421, 530), (1421, 562), (1421, 594), (1037, 658), (1293, 658), (1029, 658)],
  [(1165, 786), (1157, 786), (2437, 1554), (2437, 1034), (2437, 1130), (2437, 1098)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 64 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (12, [])
      decide (v < 12 ∧ (g v).length < 3) && (List.range 12).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 64
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 12) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 12, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 12, w ≠ v → w ∉ g v →
      (∀ u < 12, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 12, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (12, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 5 1

private def g_s2 : Graph := extend g_s1 0 1

private def g_s3 : Graph := extend g_s2 6 4

private def g_s4 : Graph := extend g_s3 11 5

private def g_s5 : Graph := extend g_s4 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 63 (extend g_s5 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 62 (extend g_s5 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 61 (extend g_s5 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 60 (extend g_s5 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 59 (extend g_s5 4 11) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 63 _ sub' cert_0
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_1
  · exact sound deg 2 61 _ sub' cert_2
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_3
  · exact sound deg 2 59 _ sub' cert_4

private theorem node_4 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact good_sound (a := 113) (b := 518) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact good_sound (a := 113) (b := 642) sub' (by decide)
  · exact good_sound (a := 113) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3618) sub' (by decide)
  · exact good_sound (a := 413) (b := 2594) sub' (by decide)

private def g_s6 : Graph := extend g_s3 11 6

private def g_s7 : Graph := extend g_s6 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 58 (extend g_s7 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 57 (extend g_s7 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 56 (extend g_s7 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 60 (extend g_s7 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 59 (extend g_s7 4 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 58 _ sub' cert_5
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_6
  · exact sound deg 2 56 _ sub' cert_7
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 2 60 _ sub' cert_8
  · exact sound deg 2 59 _ sub' cert_9

private theorem node_6 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact good_sound (a := 113) (b := 518) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact good_sound (a := 113) (b := 642) sub' (by decide)
  · exact good_sound (a := 113) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3650) sub' (by decide)
  · exact good_sound (a := 413) (b := 2626) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact good_sound (a := 113) (b := 3086) sub' (by decide)
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 113) (b := 3210) sub' (by decide)
  · exact good_sound (a := 113) (b := 3338) sub' (by decide)
  · exact good_sound (a := 113) (b := 3594) sub' (by decide)
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact absurd rfl hne

private def g_s8 : Graph := extend g_s2 6 9

private def g_s9 : Graph := extend g_s8 1 0

private def g_s10 : Graph := extend g_s9 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 54 (extend g_s10 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 52 (extend g_s10 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 50 (extend g_s10 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 48 (extend g_s10 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 46 (extend g_s10 4 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 54 _ sub' cert_10
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 3 52 _ sub' cert_11
  · exact sound deg 3 50 _ sub' cert_12
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 3 48 _ sub' cert_13
  · exact sound deg 3 46 _ sub' cert_14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 43 (extend g_s9 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 40 (extend g_s9 9 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact sound deg 4 43 _ sub' cert_15
  · exact sound deg 4 40 _ sub' cert_16
  · exact absurd rfl hne
  · exact good_sound (a := 3681) (b := 30) sub' (by decide)
  · exact good_sound (a := 2657) (b := 30) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 39 (extend g_s8 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 38 (extend g_s8 1 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_9 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 633) (b := 6) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3689) (b := 22) sub' (by decide)
  · exact good_sound (a := 413) (b := 34) sub' (by decide)
  · exact good_sound (a := 413) (b := 66) sub' (by decide)
  · exact good_sound (a := 633) (b := 130) sub' (by decide)
  · exact good_sound (a := 633) (b := 258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 39 _ sub' cert_17
  · exact sound deg 2 38 _ sub' cert_18

private theorem node_2 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 37 (extend g_s1 0 4) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s1 0 6

private def g_s12 : Graph := extend g_s11 6 4

private def g_s13 : Graph := extend g_s12 11 6

private def g_s14 : Graph := extend g_s13 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 58 (extend g_s14 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 57 (extend g_s14 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 56 (extend g_s14 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 36 (extend g_s14 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 35 (extend g_s14 4 11) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 58 _ sub' cert_20
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_21
  · exact sound deg 2 56 _ sub' cert_22
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_23
  · exact sound deg 2 35 _ sub' cert_24

private theorem node_13 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_14 deg sub'
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact good_sound (a := 113) (b := 518) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact good_sound (a := 113) (b := 642) sub' (by decide)
  · exact good_sound (a := 113) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3650) sub' (by decide)
  · exact good_sound (a := 413) (b := 2626) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact good_sound (a := 113) (b := 3086) sub' (by decide)
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 81) (b := 3114) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 113) (b := 3210) sub' (by decide)
  · exact good_sound (a := 113) (b := 3338) sub' (by decide)
  · exact good_sound (a := 113) (b := 3594) sub' (by decide)
  · exact good_sound (a := 113) (b := 3082) sub' (by decide)
  · exact absurd rfl hne

private def g_s15 : Graph := extend g_s11 6 9

private def g_s16 : Graph := extend g_s15 1 0

private def g_s17 : Graph := extend g_s16 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 54 (extend g_s17 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 52 (extend g_s17 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 50 (extend g_s17 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 34 (extend g_s17 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 3 33 (extend g_s17 4 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 54 _ sub' cert_25
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 3 52 _ sub' cert_26
  · exact sound deg 3 50 _ sub' cert_27
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 3 34 _ sub' cert_28
  · exact sound deg 3 33 _ sub' cert_29

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 43 (extend g_s16 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 4 40 (extend g_s16 9 8) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact node_17 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact sound deg 4 43 _ sub' cert_30
  · exact sound deg 4 40 _ sub' cert_31
  · exact absurd rfl hne
  · exact good_sound (a := 3681) (b := 30) sub' (by decide)
  · exact good_sound (a := 2657) (b := 30) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 32 (extend g_s15 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 31 (extend g_s15 1 11) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 633) (b := 6) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3689) (b := 22) sub' (by decide)
  · exact good_sound (a := 413) (b := 34) sub' (by decide)
  · exact good_sound (a := 413) (b := 66) sub' (by decide)
  · exact good_sound (a := 633) (b := 130) sub' (by decide)
  · exact good_sound (a := 633) (b := 258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 32 _ sub' cert_32
  · exact sound deg 2 31 _ sub' cert_33

private theorem node_11 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

private def g_s18 : Graph := extend g_s1 0 9

private def g_s19 : Graph := extend g_s18 11 9

private def g_s20 : Graph := extend g_s19 6 9

private def g_s21 : Graph := extend g_s20 1 0

private def g_s22 : Graph := extend g_s21 9 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 30 (extend g_s22 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 29 (extend g_s22 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 28 (extend g_s22 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 3 27 (extend g_s22 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 26 (extend g_s22 4 11) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 30 _ sub' cert_34
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_35
  · exact sound deg 2 28 _ sub' cert_36
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_37
  · exact sound deg 3 26 _ sub' cert_38

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 45 (extend g_s21 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 42 (extend g_s21 9 8) = true := by
  decide +kernel

private theorem node_21 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact node_22 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_39
  · exact sound deg 2 42 _ sub' cert_40
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3586) sub' (by decide)
  · exact good_sound (a := 413) (b := 2562) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 25 (extend g_s20 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 24 (extend g_s20 1 11) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_21 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 633) (b := 6) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3689) (b := 22) sub' (by decide)
  · exact good_sound (a := 413) (b := 34) sub' (by decide)
  · exact good_sound (a := 413) (b := 66) sub' (by decide)
  · exact good_sound (a := 633) (b := 130) sub' (by decide)
  · exact good_sound (a := 633) (b := 258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 25 _ sub' cert_41
  · exact sound deg 2 24 _ sub' cert_42

private theorem node_19 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 3594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact good_sound (a := 113) (b := 3594) sub' (by decide)
  · exact good_sound (a := 97) (b := 3594) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 3082) sub' (by decide)
  · exact good_sound (a := 529) (b := 3086) sub' (by decide)
  · exact good_sound (a := 529) (b := 3082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 529) (b := 3114) sub' (by decide)
  · exact good_sound (a := 529) (b := 3146) sub' (by decide)
  · exact good_sound (a := 529) (b := 3210) sub' (by decide)
  · exact good_sound (a := 529) (b := 3338) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 529) (b := 3082) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3081) (b := 534) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_19
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 3465) (b := 534) sub' (by decide)
  · exact good_sound (a := 3337) (b := 534) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 3073) (b := 534) sub' (by decide)
  · exact good_sound (a := 2049) (b := 534) sub' (by decide)

private def g_s23 : Graph := extend g_0 5 4

private def g_s24 : Graph := extend g_s23 11 5

private def g_s25 : Graph := extend g_s24 9 0

private def g_s26 : Graph := extend g_s25 6 4

private def g_s27 : Graph := extend g_s26 0 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 23 (extend g_s27 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 22 (extend g_s27 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 21 (extend g_s27 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 20 (extend g_s27 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 19 (extend g_s27 4 11) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_43
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_44
  · exact sound deg 2 21 _ sub' cert_45
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_46
  · exact sound deg 2 19 _ sub' cert_47

private theorem node_26 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_27 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3081) (b := 534) sub' (by decide)
  · exact good_sound (a := 17) (b := 3118) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 81) (b := 3118) sub' (by decide)
  · exact good_sound (a := 3465) (b := 534) sub' (by decide)
  · exact good_sound (a := 3337) (b := 534) sub' (by decide)
  · exact good_sound (a := 513) (b := 3118) sub' (by decide)
  · exact good_sound (a := 3073) (b := 534) sub' (by decide)
  · exact good_sound (a := 2049) (b := 534) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_25 deg sub'
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact good_sound (a := 49) (b := 518) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 610) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact good_sound (a := 49) (b := 642) sub' (by decide)
  · exact good_sound (a := 49) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3682) sub' (by decide)
  · exact good_sound (a := 413) (b := 2658) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 49) (b := 3082) sub' (by decide)
  · exact good_sound (a := 49) (b := 3086) sub' (by decide)
  · exact good_sound (a := 49) (b := 3082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_24 deg sub'
  · exact good_sound (a := 49) (b := 3146) sub' (by decide)
  · exact good_sound (a := 49) (b := 3210) sub' (by decide)
  · exact good_sound (a := 49) (b := 3338) sub' (by decide)
  · exact good_sound (a := 49) (b := 3594) sub' (by decide)
  · exact good_sound (a := 49) (b := 3082) sub' (by decide)
  · exact absurd rfl hne

private def g_s28 : Graph := extend g_0 5 9

private def g_s29 : Graph := extend g_s28 11 5

private def g_s30 : Graph := extend g_s29 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 18 (extend g_s30 6 4) = true := by
  decide +kernel

private def g_s31 : Graph := extend g_s30 6 9

private def g_s32 : Graph := extend g_s31 0 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 17 (extend g_s32 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 16 (extend g_s32 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 15 (extend g_s32 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 3 13 (extend g_s32 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 4 10 (extend g_s32 4 11) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 17 _ sub' cert_49
  · exact absurd rfl hne
  · exact good_sound (a := 3469) (b := 562) sub' (by decide)
  · exact good_sound (a := 3469) (b := 594) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_50
  · exact sound deg 2 15 _ sub' cert_51
  · exact good_sound (a := 3469) (b := 530) sub' (by decide)
  · exact sound deg 3 13 _ sub' cert_52
  · exact sound deg 4 10 _ sub' cert_53

private theorem node_31 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact node_32 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3081) (b := 534) sub' (by decide)
  · exact good_sound (a := 17) (b := 3118) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 593) (b := 3118) sub' (by decide)
  · exact good_sound (a := 3465) (b := 534) sub' (by decide)
  · exact good_sound (a := 3337) (b := 534) sub' (by decide)
  · exact good_sound (a := 529) (b := 3118) sub' (by decide)
  · exact good_sound (a := 3073) (b := 534) sub' (by decide)
  · exact good_sound (a := 2049) (b := 534) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_48
  · exact good_sound (a := 97) (b := 534) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_30 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 569) (b := 6) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3625) (b := 22) sub' (by decide)
  · exact good_sound (a := 413) (b := 98) sub' (by decide)
  · exact good_sound (a := 413) (b := 66) sub' (by decide)
  · exact good_sound (a := 569) (b := 130) sub' (by decide)
  · exact good_sound (a := 569) (b := 258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 3170) sub' (by decide)
  · exact good_sound (a := 413) (b := 2146) sub' (by decide)

private def g_s33 : Graph := extend g_s28 11 9

private def g_s34 : Graph := extend g_s33 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 4 8 (extend g_s34 8 9) = true := by
  decide +kernel

private def g_s35 : Graph := extend g_s34 8 10

private def g_s36 : Graph := extend g_s35 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 4 4 (extend g_s36 1 0) = true := by
  decide +kernel

private theorem node_36 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 4 _ sub' cert_55
  · exact absurd rfl hne
  · exact good_sound (a := 617) (b := 6) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 617) (b := 22) sub' (by decide)
  · exact good_sound (a := 397) (b := 98) sub' (by decide)
  · exact good_sound (a := 397) (b := 66) sub' (by decide)
  · exact good_sound (a := 617) (b := 130) sub' (by decide)
  · exact good_sound (a := 617) (b := 258) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 617) (b := 1046) sub' (by decide)
  · exact good_sound (a := 617) (b := 2070) sub' (by decide)

private theorem node_35 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_36 deg sub'
  · exact good_sound (a := 1429) (b := 10) sub' (by decide)
  · exact good_sound (a := 625) (b := 14) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1429) (b := 106) sub' (by decide)
  · exact good_sound (a := 1429) (b := 74) sub' (by decide)
  · exact good_sound (a := 625) (b := 138) sub' (by decide)
  · exact good_sound (a := 625) (b := 266) sub' (by decide)
  · exact good_sound (a := 1429) (b := 522) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1429) (b := 2570) sub' (by decide)

private def g_s37 : Graph := extend g_s34 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 4 0 (extend g_s37 9 2) = true := by
  decide +kernel

private theorem node_37 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 609) (b := 30) sub' (by decide)
  · exact good_sound (a := 413) (b := 514) sub' (by decide)
  · exact sound deg 4 0 _ sub' cert_56
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 413) (b := 546) sub' (by decide)
  · exact good_sound (a := 413) (b := 578) sub' (by decide)
  · exact good_sound (a := 3041) (b := 30) sub' (by decide)
  · exact good_sound (a := 2913) (b := 30) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 413) (b := 3586) sub' (by decide)
  · exact good_sound (a := 413) (b := 2562) sub' (by decide)

private theorem node_34 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 3594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 389) (b := 3594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 405) (b := 3594) sub' (by decide)
  · exact good_sound (a := 421) (b := 3594) sub' (by decide)
  · exact good_sound (a := 453) (b := 3594) sub' (by decide)
  · exact good_sound (a := 389) (b := 3594) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 8 _ sub' cert_54
  · exact node_35 deg sub'
  · exact node_37 deg sub'

private theorem node_33 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 97) (b := 3594) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3177) (b := 534) sub' (by decide)
  · exact good_sound (a := 113) (b := 3594) sub' (by decide)
  · exact good_sound (a := 97) (b := 3594) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3561) (b := 534) sub' (by decide)
  · exact good_sound (a := 3433) (b := 534) sub' (by decide)
  · exact node_34 deg sub'
  · exact good_sound (a := 3169) (b := 534) sub' (by decide)
  · exact good_sound (a := 2145) (b := 534) sub' (by decide)

private theorem node_28 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 561) (b := 3082) sub' (by decide)
  · exact good_sound (a := 561) (b := 3086) sub' (by decide)
  · exact good_sound (a := 561) (b := 3082) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_29 deg sub'
  · exact good_sound (a := 561) (b := 3146) sub' (by decide)
  · exact good_sound (a := 561) (b := 3210) sub' (by decide)
  · exact good_sound (a := 561) (b := 3338) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 561) (b := 3082) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 12, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33) (b := 534) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 3113) (b := 534) sub' (by decide)
  · exact node_23 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3497) (b := 534) sub' (by decide)
  · exact good_sound (a := 3369) (b := 534) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 3105) (b := 534) sub' (by decide)
  · exact good_sound (a := 2081) (b := 534) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 12, (∀ w ∈ m v, w < 12 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 12, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_28785

theorem PEqualNP.Outside.L_lib_28785 :
  let N : List (List ℕ) := [[2, 5], [3, 9], [1, 7], [4, 10], [0, 2], [2, 6], [1, 2], [1, 8], [1, 3], [3, 4], [4, 11], [0, 4]]
  ∀ M : List (List ℕ), M.length = 12 →
    (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_28785.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
