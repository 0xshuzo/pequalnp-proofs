import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29182

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 4 ∧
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
  a.testBit 0 && b.testBit 4 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
  [(11, [1, 16, 30, 19, 31, 0, 0, 32, 33, 34, 20, 0, 26]), (1, [2, 0, 0, 0, 35, 3, 35, 36, 37, 38, 11, 35, 35]), (12, [0, 0, 39, 40, 41, 42, 41, 43, 44, 45, 46, 41, 0]), (12, [0, 0, 39, 47, 41, 4, 41, 43, 44, 45, 48, 41, 0]), (6, [0, 5, 49, 50, 51, 8, 0, 52, 53, 54, 55, 51, 0]), (9, [56, 56, 56, 0, 0, 57, 6, 56, 58, 0, 59, 60, 61]), (10, [62, 62, 62, 62, 0, 0, 7, 62, 63, 64, 0, 65, 66]), (5, [0, 67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 70, 75]), (9, [56, 56, 56, 0, 0, 57, 9, 56, 58, 0, 59, 60, 76]), (10, [62, 62, 62, 62, 0, 0, 10, 62, 63, 64, 0, 65, 77]), (5, [0, 67, 68, 69, 70, 0, 0, 71, 72, 73, 74, 70, 75]), (3, [78, 12, 78, 0, 0, 79, 13, 78, 80, 81, 0, 82, 15]), (12, [0, 0, 39, 83, 41, 84, 41, 43, 44, 45, 85, 41, 0]), (5, [0, 86, 87, 14, 88, 0, 0, 89, 90, 91, 92, 88, 93]), (9, [94, 94, 94, 0, 0, 57, 69, 94, 95, 0, 59, 96, 97]), (6, [0, 98, 49, 99, 51, 100, 0, 52, 53, 54, 101, 51, 0]), (9, [102, 17, 102, 0, 0, 57, 103, 102, 104, 0, 59, 18, 105]), (12, [0, 0, 39, 106, 41, 56, 41, 43, 44, 45, 107, 41, 0]), (12, [0, 0, 39, 108, 41, 60, 41, 43, 44, 45, 109, 41, 0]), (1, [110, 0, 0, 0, 35, 111, 112, 110, 113, 38, 114, 35, 115]), (1, [116, 0, 0, 0, 35, 117, 118, 116, 119, 38, 21, 35, 120]), (3, [121, 121, 121, 0, 0, 122, 123, 121, 124, 125, 0, 22, 126]), (4, [23, 127, 128, 129, 0, 0, 130, 131, 132, 133, 134, 0, 135]), (9, [136, 136, 136, 0, 0, 137, 138, 136, 139, 0, 59, 24, 140]), (5, [0, 141, 142, 96, 143, 0, 0, 144, 145, 146, 147, 25, 148]), (10, [149, 149, 149, 149, 0, 0, 70, 149, 150, 151, 0, 152, 153]), (9, [102, 27, 102, 0, 0, 57, 154, 102, 104, 0, 59, 28, 29]), (12, [0, 0, 39, 106, 41, 56, 41, 43, 44, 45, 107, 41, 0]), (6, [0, 155, 49, 156, 51, 157, 0, 52, 53, 54, 158, 51, 0]), (6, [0, 61, 49, 159, 51, 76, 0, 52, 53, 54, 160, 51, 0])]
]

def leaves : List (List (Nat × Nat)) := [
  [(1195, 2580), (1199, 2064), (1323, 2708), (1195, 2836), (1199, 2576), (1197, 6226), (1325, 6354), (1197, 6482), (1197, 6738), (1195, 6740), (131, 7288), (1199, 6224), (131, 6256), (1323, 6868), (1195, 6996), (1199, 6736), (131, 7280), (163, 7256), (163, 7248), (1195, 2644), (163, 3160), (1199, 2128), (1323, 2772), (1195, 2900), (1199, 2640), (163, 3152), (647, 6256), (677, 7258), (903, 6256), (1701, 6234), (2695, 4208), (4741, 3194)],
  [(1167, 6256), (1423, 6256), (1679, 6256), (3215, 4208), (5261, 2162), (1229, 2098), (1227, 2612), (711, 3128), (1231, 2096), (1355, 2740), (1227, 2868), (1231, 2608), (711, 3120), (1231, 6192), (4743, 2160), (5263, 2160), (141, 7282), (173, 7250), (397, 7282), (653, 7282), (2189, 5234), (1187, 6232), (143, 6256), (143, 7280), (205, 3122), (203, 2612), (207, 2096), (331, 2740), (203, 2868), (207, 2608), (207, 3120), (205, 7218)],
  [(647, 3128), (903, 3128), (2759, 1080), (4743, 3128), (4237, 3186), (1187, 2136), (4239, 2160), (4239, 3184), (645, 7290), (709, 3098), (901, 7290), (4741, 3098), (647, 7288), (647, 7280), (2695, 5240), (2695, 5232), (131, 3096), (163, 3096), (195, 3096), (387, 3096), (1187, 2072), (4227, 3096), (131, 3088), (163, 3088), (195, 3088), (387, 3088), (4227, 3088), (143, 3088), (175, 3088), (207, 3088), (399, 3088), (655, 3088)],
  [(4239, 3088), (2221, 1042), (1195, 532), (1187, 24), (2221, 5202), (1323, 660), (1195, 788), (1199, 528), (2223, 1040), (2221, 5138), (647, 3088), (679, 3088), (711, 3088), (903, 3088), (4743, 3088), (2253, 1074), (2251, 564), (2255, 48), (2379, 692), (2251, 820), (2255, 560), (2255, 1072), (2253, 5170), (1167, 2096), (1423, 2096), (1679, 2096), (3717, 4218), (5263, 2096), (709, 7194), (6789, 1146), (6791, 1144), (6791, 112)],
  [(6791, 1136), (4743, 3192), (4743, 3184)]
]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 30 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 30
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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 11 (extend g_s1 1 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)
  · exact good_sound (a := 1325) (b := 6354) sub' (by decide)
  · exact good_sound (a := 1197) (b := 6482) sub' (by decide)
  · exact good_sound (a := 1197) (b := 6738) sub' (by decide)
  · exact sound deg 4 11 _ sub' cert_2
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 16 (extend g_0 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 19 (extend g_0 11 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 21 (extend g_s2 1 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 3088) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)
  · exact good_sound (a := 163) (b := 3088) sub' (by decide)
  · exact good_sound (a := 195) (b := 3088) sub' (by decide)
  · exact good_sound (a := 131) (b := 3088) sub' (by decide)
  · exact good_sound (a := 387) (b := 3088) sub' (by decide)
  · exact good_sound (a := 1197) (b := 6738) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_5
  · exact good_sound (a := 1197) (b := 6226) sub' (by decide)
  · exact good_sound (a := 4227) (b := 3088) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 26 (extend g_0 11 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact sound deg 3 16 _ sub' cert_3
  · exact good_sound (a := 1195) (b := 2580) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_4
  · exact good_sound (a := 1199) (b := 2064) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1323) (b := 2708) sub' (by decide)
  · exact good_sound (a := 1195) (b := 2836) sub' (by decide)
  · exact good_sound (a := 1199) (b := 2576) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact sound deg 3 26 _ sub' cert_6

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29182

theorem PEqualNP.Outside.L_lib_29182 : let N : List (List ℕ) := [[7, 8], [2, 3], [3, 9], [4, 10], [5, 11], [0, 6], [0, 12], [1, 2, 8], [1, 2], [3, 4], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29182.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
