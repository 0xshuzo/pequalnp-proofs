import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29851

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 6], [0, 6], [0, 12], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 2 && b.testBit 11 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 53, 0, 0, 53, 22, 53, 54, 55, 56, 0, 53, 53]), (1, [2, 0, 0, 9, 57, 16, 57, 58, 59, 60, 0, 57, 57]), (2, [61, 3, 0, 0, 4, 62, 6, 63, 64, 65, 66, 0, 7]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [5, 69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77]), (5, [0, 78, 79, 79, 80, 0, 0, 81, 82, 83, 84, 80, 85]), (5, [0, 86, 79, 79, 87, 0, 0, 81, 82, 83, 84, 87, 88]), (5, [0, 89, 79, 79, 90, 0, 0, 81, 82, 83, 84, 90, 8]), (12, [0, 0, 91, 92, 93, 92, 93, 94, 95, 96, 97, 93, 0]), (2, [61, 10, 0, 0, 11, 62, 13, 63, 64, 65, 66, 0, 14]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [12, 69, 70, 0, 0, 0, 71, 72, 73, 74, 98, 76, 77]), (5, [0, 78, 79, 79, 80, 0, 0, 81, 82, 83, 99, 80, 85]), (5, [0, 86, 79, 79, 87, 0, 0, 81, 82, 83, 100, 87, 88]), (5, [0, 89, 79, 79, 90, 0, 0, 81, 82, 83, 101, 90, 15]), (12, [0, 0, 91, 92, 93, 92, 93, 94, 95, 96, 102, 93, 0]), (2, [61, 17, 0, 0, 18, 62, 19, 63, 64, 65, 66, 0, 20]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [103, 69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77]), (5, [0, 86, 79, 79, 87, 0, 0, 81, 82, 83, 100, 87, 88]), (5, [0, 89, 79, 79, 90, 0, 0, 81, 82, 83, 101, 90, 21]), (12, [0, 0, 91, 92, 93, 92, 93, 94, 95, 96, 102, 93, 0]), (1, [23, 0, 0, 29, 57, 41, 57, 58, 59, 60, 0, 57, 57]), (2, [61, 24, 0, 0, 25, 62, 26, 63, 64, 65, 66, 0, 27]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [104, 69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77]), (5, [0, 86, 105, 105, 87, 0, 0, 106, 107, 108, 84, 87, 88]), (5, [0, 89, 105, 105, 90, 0, 0, 106, 107, 108, 84, 90, 28]), (12, [0, 0, 91, 109, 93, 109, 93, 110, 111, 112, 97, 93, 0]), (2, [61, 30, 0, 0, 31, 62, 32, 63, 64, 65, 66, 0, 35]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [104, 69, 70, 0, 0, 0, 71, 72, 73, 74, 98, 76, 77])]
private def br_1 : List (Nat × List Nat) := [(3, [104, 113, 70, 0, 0, 0, 33, 72, 73, 74, 114, 115, 116]), (5, [0, 117, 34, 87, 118, 0, 0, 119, 120, 121, 122, 118, 123]), (9, [124, 0, 0, 125, 124, 126, 124, 124, 124, 0, 127, 124, 124]), (6, [0, 128, 36, 129, 130, 129, 0, 131, 132, 133, 134, 130, 0]), (3, [104, 135, 70, 0, 0, 0, 136, 72, 73, 74, 137, 138, 37]), (9, [139, 0, 0, 140, 139, 139, 139, 139, 139, 0, 141, 139, 38]), (4, [142, 143, 39, 144, 0, 0, 0, 142, 142, 142, 145, 146, 142]), (5, [0, 147, 124, 124, 148, 0, 0, 149, 150, 151, 152, 148, 40]), (12, [0, 0, 91, 153, 93, 154, 93, 155, 156, 157, 102, 93, 0]), (2, [61, 42, 0, 0, 43, 62, 44, 63, 64, 65, 66, 0, 47]), (9, [67, 0, 0, 67, 67, 67, 67, 67, 67, 0, 68, 67, 67]), (3, [104, 69, 70, 0, 0, 0, 71, 72, 73, 74, 75, 76, 77]), (3, [104, 113, 70, 0, 0, 0, 45, 72, 73, 74, 75, 115, 116]), (5, [0, 117, 46, 87, 118, 0, 0, 119, 120, 121, 122, 118, 123]), (9, [124, 0, 0, 125, 124, 126, 124, 124, 124, 0, 127, 124, 124]), (6, [0, 128, 48, 129, 130, 129, 0, 131, 132, 133, 134, 130, 0]), (3, [104, 135, 70, 0, 0, 0, 136, 72, 73, 74, 75, 138, 49]), (9, [139, 0, 0, 140, 139, 139, 139, 139, 139, 0, 141, 139, 50]), (4, [142, 143, 51, 144, 0, 0, 0, 142, 142, 142, 145, 146, 142]), (5, [0, 147, 124, 124, 148, 0, 0, 149, 150, 151, 152, 148, 52]), (12, [0, 0, 91, 153, 93, 154, 93, 155, 156, 157, 158, 93, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(173, 7250), (301, 7890), (173, 8018), (173, 7762), (173, 6226), (301, 6866), (173, 6994), (173, 6738), (133, 7290), (165, 7258), (132, 8059), (260, 7931), (516, 7675), (1028, 7163), (6, 7161), (6, 8185), (181, 3082), (12, 8179), (181, 7242), (140, 8051), (268, 7923), (524, 7667), (1036, 7155), (181, 2056), (181, 7178), (213, 3114), (44, 8147), (141, 2096), (172, 8019), (300, 7891), (556, 7635), (1068, 7123)]
private def lf_1 : List (Nat × Nat) := [(213, 7210), (197, 3130), (197, 2104), (197, 7226), (4229, 3130), (4102, 2104), (4100, 4091), (4140, 4051), (173, 6224), (4268, 3923), (4396, 3795), (4652, 3539), (5164, 3027), (181, 3080), (1076, 2955), (197, 3128), (4102, 3128), (5124, 3067), (141, 6258), (141, 7282), (44, 7123), (172, 6995), (300, 6867), (556, 6611), (4140, 3027), (4268, 2899), (4396, 2771), (4652, 2515), (197, 3082), (197, 3080), (197, 2056), (197, 7178)]
private def lf_2 : List (Nat × Nat) := [(205, 3122), (205, 2096), (333, 3762), (205, 3890), (205, 3634), (205, 3120), (205, 7218), (44, 7121), (4166, 3001), (4174, 2993), (4174, 4017), (4229, 3194), (4102, 2168), (173, 2128), (4357, 3834), (4229, 3962), (4229, 3706), (4102, 3192), (4229, 3082), (76, 4019), (4102, 3080), (4102, 2056), (4110, 3057), (4102, 3065), (4110, 4081), (108, 7057), (4229, 3098), (4102, 2072), (4102, 3096), (108, 2064), (46, 7121), (4110, 2096)]
private def lf_3 : List (Nat × Nat) := [(172, 6993), (300, 6865), (4237, 3634), (1068, 7121), (4108, 4083), (4132, 4059), (301, 6864), (173, 6992), (173, 6736), (5132, 3059)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 53 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 53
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
private theorem cert_0 : check 5 1 (extend g_0 10 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 23 (extend g_s1 1 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 30 (extend g_s2 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 31 (extend g_s2 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 32 (extend g_s2 2 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 36 (extend g_s3 6 2) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4229) (b := 3194) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_5
  · exact good_sound (a := 4102) (b := 2168) sub' (by decide)
  · exact good_sound (a := 173) (b := 2128) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4357) (b := 3834) sub' (by decide)
  · exact good_sound (a := 4229) (b := 3962) sub' (by decide)
  · exact good_sound (a := 4229) (b := 3706) sub' (by decide)
  · exact good_sound (a := 4102) (b := 3192) sub' (by decide)
  · exact good_sound (a := 173) (b := 2128) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7290) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 31 _ sub' cert_3
  · exact good_sound (a := 165) (b := 7258) sub' (by decide)
  · exact sound deg 4 32 _ sub' cert_4
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact good_sound (a := 516) (b := 7675) sub' (by decide)
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'

private def g_s4 : Graph := extend g_s1 1 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 42 (extend g_s4 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 43 (extend g_s4 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 44 (extend g_s4 2 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 48 (extend g_s5 6 2) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4229) (b := 3194) sub' (by decide)
  · exact sound deg 6 48 _ sub' cert_9
  · exact good_sound (a := 4102) (b := 2168) sub' (by decide)
  · exact good_sound (a := 173) (b := 2128) sub' (by decide)
  · exact good_sound (a := 4102) (b := 2168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4357) (b := 3834) sub' (by decide)
  · exact good_sound (a := 4229) (b := 3962) sub' (by decide)
  · exact good_sound (a := 4229) (b := 3706) sub' (by decide)
  · exact good_sound (a := 4102) (b := 3192) sub' (by decide)
  · exact good_sound (a := 173) (b := 2128) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 7290) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 43 _ sub' cert_7
  · exact good_sound (a := 165) (b := 7258) sub' (by decide)
  · exact sound deg 4 44 _ sub' cert_8
  · exact good_sound (a := 132) (b := 8059) sub' (by decide)
  · exact good_sound (a := 260) (b := 7931) sub' (by decide)
  · exact good_sound (a := 516) (b := 7675) sub' (by decide)
  · exact good_sound (a := 1028) (b := 7163) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 23 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 173) (b := 6226) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 173) (b := 6226) sub' (by decide)
  · exact good_sound (a := 301) (b := 6866) sub' (by decide)
  · exact good_sound (a := 173) (b := 6994) sub' (by decide)
  · exact good_sound (a := 173) (b := 6738) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 173) (b := 6226) sub' (by decide)
  · exact good_sound (a := 173) (b := 6226) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 173) (b := 7250) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 173) (b := 7250) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 173) (b := 7250) sub' (by decide)
  · exact good_sound (a := 301) (b := 7890) sub' (by decide)
  · exact good_sound (a := 173) (b := 8018) sub' (by decide)
  · exact good_sound (a := 173) (b := 7762) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 173) (b := 7250) sub' (by decide)
  · exact good_sound (a := 173) (b := 7250) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29851

theorem PEqualNP.Outside.L_lib_29851 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 6], [0, 6], [0, 12], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29851.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
