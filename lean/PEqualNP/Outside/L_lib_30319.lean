import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30319

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 5], [5, 10], [0, 6], [0, 12], [1, 8], [1, 2], [2, 3], [5, 11], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 12 ∧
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
  a.testBit 6 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 1, 42, 19, 43, 23, 0, 44, 45, 24, 46, 47, 0]), (11, [48, 2, 48, 6, 48, 0, 0, 48, 48, 10, 48, 0, 48]), (8, [49, 0, 0, 50, 3, 51, 49, 49, 0, 52, 4, 5, 53]), (2, [54, 55, 0, 0, 0, 56, 54, 54, 54, 55, 57, 58, 55]), (4, [59, 60, 60, 60, 0, 0, 61, 59, 59, 60, 0, 62, 60]), (10, [63, 64, 64, 64, 64, 0, 65, 63, 63, 64, 0, 0, 64]), (8, [49, 0, 0, 66, 7, 51, 49, 49, 0, 67, 8, 9, 53]), (2, [54, 55, 0, 0, 0, 56, 54, 54, 54, 55, 68, 69, 55]), (3, [70, 71, 72, 0, 0, 0, 73, 70, 70, 71, 74, 75, 71]), (3, [76, 77, 77, 0, 0, 0, 78, 76, 76, 77, 74, 75, 77]), (1, [11, 0, 0, 79, 80, 81, 82, 17, 18, 0, 83, 84, 85]), (12, [0, 0, 86, 86, 86, 12, 13, 87, 88, 86, 86, 86, 0]), (5, [0, 89, 90, 90, 90, 0, 0, 91, 92, 90, 90, 90, 93]), (8, [49, 0, 0, 50, 14, 51, 49, 49, 0, 67, 15, 16, 53]), (2, [54, 55, 0, 0, 0, 56, 54, 54, 54, 55, 57, 58, 55]), (3, [94, 71, 72, 0, 0, 0, 73, 94, 94, 71, 74, 75, 71]), (3, [95, 77, 77, 0, 0, 0, 78, 95, 95, 77, 74, 75, 77]), (0, [0, 0, 96, 97, 98, 99, 100, 0, 101, 102, 103, 104, 105]), (7, [106, 0, 107, 108, 109, 110, 106, 0, 0, 111, 112, 113, 114]), (11, [115, 115, 115, 20, 115, 0, 0, 115, 115, 115, 115, 0, 115]), (2, [54, 116, 0, 0, 0, 56, 54, 54, 54, 116, 21, 22, 116]), (4, [117, 118, 117, 118, 0, 0, 119, 117, 117, 118, 0, 120, 118]), (10, [121, 122, 121, 122, 122, 0, 123, 121, 121, 122, 0, 0, 122]), (11, [124, 124, 124, 124, 124, 0, 0, 124, 124, 124, 124, 0, 124]), (11, [125, 125, 125, 25, 125, 0, 0, 125, 125, 31, 125, 0, 125]), (2, [54, 126, 0, 0, 0, 56, 54, 54, 54, 26, 29, 30, 126]), (1, [127, 0, 0, 128, 128, 129, 27, 127, 127, 0, 128, 128, 130]), (8, [49, 0, 0, 131, 55, 51, 49, 49, 0, 28, 132, 133, 134]), (9, [135, 136, 0, 0, 137, 138, 139, 135, 135, 0, 140, 141, 136]), (4, [142, 118, 142, 118, 0, 0, 143, 142, 142, 118, 0, 120, 118]), (10, [144, 122, 144, 122, 122, 0, 145, 144, 144, 122, 0, 0, 122]), (2, [54, 126, 0, 0, 0, 56, 54, 54, 54, 32, 40, 41, 126])]
private def br_1 : List (Nat × List Nat) := [(1, [127, 0, 0, 146, 147, 129, 33, 127, 127, 0, 148, 149, 130]), (8, [49, 0, 0, 50, 55, 51, 49, 49, 0, 34, 132, 133, 134]), (3, [35, 71, 39, 0, 0, 0, 150, 151, 152, 71, 74, 75, 71]), (9, [36, 153, 0, 0, 154, 155, 139, 156, 157, 0, 158, 159, 153]), (5, [0, 160, 160, 160, 160, 0, 0, 37, 38, 89, 160, 160, 160]), (0, [0, 0, 161, 162, 163, 164, 165, 0, 166, 167, 168, 169, 170]), (7, [171, 0, 172, 173, 174, 175, 171, 0, 0, 176, 177, 178, 179]), (9, [180, 153, 0, 0, 154, 181, 139, 180, 180, 0, 158, 159, 153]), (4, [142, 118, 142, 118, 0, 0, 143, 142, 142, 118, 0, 120, 118]), (10, [144, 122, 144, 122, 122, 0, 145, 144, 144, 122, 0, 0, 122])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3156, 5035), (3152, 5039), (3540, 4651), (3412, 4779), (3136, 5055), (2112, 6079), (618, 7573), (449, 7710), (489, 7702), (481, 7710), (1001, 7190), (110, 4481), (453, 7706), (497, 4614), (485, 7706), (497, 7686), (497, 6662), (618, 4501), (1505, 4638), (86, 7585), (1505, 6686), (618, 5525), (2497, 5662), (1118, 6561), (3158, 4521), (3158, 5033), (3142, 4529), (2118, 5553), (118, 7561), (501, 4618), (1505, 4622), (78, 7585)]
private def lf_1 : List (Nat × Nat) := [(501, 7690), (501, 6666), (118, 6537), (2497, 4622), (78, 6561), (106, 8085), (3154, 4525), (98, 8093), (66, 8125), (3138, 4541), (2114, 5565), (493, 4098), (67, 7708), (67, 8092), (67, 7964), (3541, 4650), (67, 7740), (67, 8124), (67, 7996), (67, 4128), (118, 8073), (118, 7049), (109, 4482), (105, 8086), (113, 4482), (97, 8094), (65, 8094), (365, 4226), (621, 4482), (1121, 4482), (2113, 4482), (194, 4097)]
private def lf_2 : List (Nat × Nat) := [(193, 7966), (237, 4354), (233, 7958), (241, 4354), (225, 7966), (749, 4354), (1249, 4354), (2241, 4354), (322, 4225), (104, 8087), (104, 4999), (104, 5015), (1509, 4634), (88, 8103), (1509, 6682), (104, 6039), (2501, 5658), (1112, 7079), (96, 8095), (616, 7575), (616, 4487), (580, 4483), (965, 7194), (580, 4515), (965, 4098), (489, 4614), (1505, 4614), (2497, 4614), (580, 4481), (961, 7198), (493, 4610), (3664, 4527)]
private def lf_3 : List (Nat × Nat) := [(993, 7198), (576, 7615), (3648, 4543), (2624, 5567), (616, 4503), (600, 7591), (616, 5527), (1624, 6567), (580, 7611), (580, 7603), (580, 7587), (580, 6563), (584, 7607), (968, 7223), (840, 7351), (461, 4610), (461, 7698), (608, 4495), (960, 7231), (832, 7359), (461, 7682), (461, 6658), (961, 7230), (3157, 5034), (73, 8118), (113, 4614), (97, 7710), (65, 8126), (833, 7358), (577, 7614), (1121, 4614), (2113, 6078)]
private def lf_4 : List (Nat × Nat) := [(580, 4097), (193, 7998), (3285, 4906), (201, 7990), (241, 4614), (225, 7710), (705, 7486), (1249, 4614), (2241, 5950), (580, 4225), (961, 4110), (993, 4110)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 42 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 42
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
private theorem cert_0 : check 6 1 (extend g_0 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 19 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 23 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 25 (extend g_s1 11 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 11 9

private def g_s3 : Graph := extend g_s2 2 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 33 (extend g_s3 1 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 580) (b := 4483) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 580) (b := 7611) sub' (by decide)
  · exact good_sound (a := 580) (b := 7603) sub' (by decide)
  · exact good_sound (a := 580) (b := 4515) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_4
  · exact good_sound (a := 580) (b := 4483) sub' (by decide)
  · exact good_sound (a := 580) (b := 4483) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 580) (b := 7587) sub' (by decide)
  · exact good_sound (a := 580) (b := 6563) sub' (by decide)
  · exact good_sound (a := 965) (b := 4098) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 40 (extend g_s2 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 41 (extend g_s2 2 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact good_sound (a := 616) (b := 4487) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 485) (b := 7706) sub' (by decide)
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact good_sound (a := 453) (b := 7706) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 2 40 _ sub' cert_5
  · exact sound deg 2 41 _ sub' cert_6
  · exact good_sound (a := 616) (b := 4487) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact sound deg 5 25 _ sub' cert_3
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 616) (b := 7575) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 3156) (b := 5035) sub' (by decide)
  · exact sound deg 4 19 _ sub' cert_1
  · exact good_sound (a := 3152) (b := 5039) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 3540) (b := 4651) sub' (by decide)
  · exact good_sound (a := 3412) (b := 4779) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 3136) (b := 5055) sub' (by decide)
  · exact good_sound (a := 2112) (b := 6079) sub' (by decide)
  · exact absurd (by decide) hn

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30319

theorem PEqualNP.Outside.L_lib_30319 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 10], [0, 6], [0, 12], [1, 8], [1, 2], [2, 3], [5, 11], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30319.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
