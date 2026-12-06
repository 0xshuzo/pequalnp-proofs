import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29840

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [3, 4], [1, 3], [4, 11], [5, 7], [6, 8], [8, 12], [5, 6], [0, 2], [2, 10], [2, 3], [4, 5], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 7 ∧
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
  a.testBit 1 && b.testBit 7 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [63, 1, 4, 63, 0, 0, 63, 63, 12, 63, 63, 0, 63]), (2, [64, 0, 0, 0, 65, 64, 64, 64, 64, 64, 64, 2, 64]), (4, [66, 67, 68, 69, 0, 0, 70, 0, 71, 72, 73, 3, 74]), (3, [75, 76, 77, 0, 0, 77, 78, 77, 77, 79, 80, 0, 81]), (10, [82, 5, 0, 0, 83, 84, 82, 82, 84, 82, 0, 11, 82]), (1, [85, 0, 86, 0, 0, 87, 88, 6, 89, 90, 91, 92, 93]), (4, [94, 67, 68, 7, 0, 0, 95, 0, 71, 96, 97, 9, 98]), (2, [99, 0, 0, 0, 8, 99, 99, 99, 99, 99, 99, 69, 99]), (8, [0, 100, 0, 100, 101, 102, 102, 102, 0, 103, 104, 105, 102]), (3, [77, 10, 77, 0, 0, 77, 77, 77, 77, 77, 77, 0, 77]), (2, [106, 0, 0, 0, 76, 106, 106, 106, 106, 106, 106, 76, 106]), (3, [107, 108, 109, 0, 0, 110, 107, 107, 111, 107, 107, 0, 107]), (10, [82, 13, 0, 0, 112, 113, 82, 82, 19, 82, 0, 62, 82]), (1, [85, 0, 86, 0, 0, 87, 88, 14, 89, 90, 91, 114, 93]), (4, [94, 67, 68, 15, 0, 0, 95, 0, 71, 96, 97, 17, 98]), (2, [99, 0, 0, 0, 16, 99, 99, 99, 99, 99, 99, 69, 99]), (5, [115, 116, 117, 116, 118, 0, 0, 119, 0, 120, 121, 122, 123]), (3, [77, 18, 77, 0, 0, 77, 77, 77, 77, 77, 77, 0, 77]), (2, [106, 0, 0, 0, 76, 106, 106, 106, 106, 106, 106, 76, 106]), (3, [107, 124, 125, 0, 0, 20, 107, 107, 41, 107, 107, 0, 107]), (9, [126, 21, 0, 23, 127, 128, 126, 126, 32, 0, 0, 129, 126]), (4, [130, 67, 131, 132, 0, 0, 133, 0, 71, 134, 22, 135, 136]), (8, [0, 137, 0, 138, 137, 139, 139, 139, 0, 140, 137, 141, 139]), (5, [24, 142, 143, 142, 144, 0, 0, 145, 0, 28, 146, 147, 30]), (4, [25, 67, 131, 132, 0, 0, 148, 0, 71, 27, 149, 135, 150]), (8, [0, 26, 0, 151, 152, 153, 153, 153, 0, 154, 155, 156, 153]), (2, [157, 0, 0, 0, 158, 159, 159, 159, 159, 157, 160, 161, 159]), (0, [0, 162, 0, 163, 164, 165, 165, 165, 165, 0, 166, 167, 165]), (0, [0, 29, 0, 168, 169, 170, 171, 171, 171, 0, 172, 173, 171]), (2, [174, 0, 0, 0, 175, 176, 174, 174, 174, 176, 177, 178, 174]), (12, [0, 179, 180, 179, 179, 179, 181, 181, 0, 31, 182, 183, 0]), (0, [0, 184, 0, 185, 164, 170, 186, 186, 187, 0, 188, 189, 186])]
private def br_1 : List (Nat × List Nat) := [(5, [33, 142, 143, 142, 144, 0, 0, 145, 0, 37, 190, 147, 39]), (4, [34, 67, 131, 132, 0, 0, 148, 0, 71, 36, 191, 135, 150]), (8, [0, 35, 0, 151, 152, 153, 153, 153, 0, 154, 155, 156, 153]), (2, [157, 0, 0, 0, 158, 192, 192, 192, 192, 157, 157, 66, 192]), (0, [0, 162, 0, 163, 164, 193, 186, 186, 193, 0, 194, 195, 186]), (0, [0, 38, 0, 168, 164, 170, 186, 186, 196, 0, 197, 198, 186]), (2, [199, 0, 0, 0, 200, 176, 199, 199, 199, 176, 176, 201, 199]), (12, [0, 179, 180, 179, 179, 179, 181, 181, 0, 40, 202, 183, 0]), (0, [0, 184, 0, 185, 164, 170, 186, 186, 203, 0, 204, 205, 186]), (9, [126, 42, 0, 44, 206, 207, 126, 126, 53, 0, 0, 208, 126]), (4, [130, 67, 131, 132, 0, 0, 133, 0, 71, 134, 43, 135, 136]), (8, [0, 137, 0, 138, 137, 139, 139, 139, 0, 140, 137, 141, 139]), (5, [45, 144, 143, 144, 144, 0, 0, 209, 0, 49, 146, 147, 51]), (4, [46, 67, 131, 132, 0, 0, 148, 0, 71, 48, 149, 135, 150]), (8, [0, 47, 0, 151, 210, 153, 153, 153, 0, 154, 155, 156, 153]), (2, [211, 0, 0, 0, 212, 211, 211, 211, 159, 211, 211, 213, 211]), (0, [0, 162, 0, 163, 214, 165, 165, 165, 165, 0, 166, 167, 165]), (0, [0, 50, 0, 168, 214, 215, 171, 171, 171, 0, 172, 173, 171]), (2, [174, 0, 0, 0, 216, 217, 174, 174, 174, 217, 177, 178, 174]), (12, [0, 179, 180, 179, 179, 179, 181, 181, 0, 52, 182, 183, 0]), (0, [0, 184, 0, 185, 214, 215, 186, 186, 187, 0, 188, 189, 186]), (5, [54, 144, 143, 144, 144, 0, 0, 209, 0, 58, 190, 147, 60]), (4, [55, 67, 131, 132, 0, 0, 148, 0, 71, 57, 191, 135, 150]), (8, [0, 56, 0, 151, 210, 153, 153, 153, 0, 154, 155, 156, 153]), (2, [211, 0, 0, 0, 212, 211, 211, 211, 192, 211, 211, 213, 211]), (0, [0, 162, 0, 163, 214, 193, 186, 186, 193, 0, 194, 195, 186]), (0, [0, 59, 0, 168, 214, 215, 186, 186, 196, 0, 197, 198, 186]), (2, [199, 0, 0, 0, 216, 217, 199, 199, 199, 217, 217, 201, 199]), (12, [0, 179, 180, 179, 179, 179, 181, 181, 0, 61, 202, 183, 0]), (0, [0, 184, 0, 185, 214, 215, 186, 186, 203, 0, 204, 205, 186]), (3, [107, 108, 109, 0, 0, 110, 107, 107, 111, 107, 107, 0, 107])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(310, 7881), (2058, 6117), (2058, 6133), (1563, 6628), (18, 8173), (22, 8169), (26, 8165), (5723, 2468), (278, 7913), (1562, 6629), (1050, 7141), (5659, 2532), (1547, 6644), (10, 8181), (2066, 6125), (5707, 2484), (1546, 6645), (1034, 7157), (5643, 2548), (318, 5825), (2062, 6129), (2062, 6113), (1539, 6652), (6, 8185), (294, 7897), (5699, 2492), (262, 7929), (1538, 6653), (1026, 7165), (2054, 6137), (5635, 2556), (1555, 6636)]
private def lf_1 : List (Nat × Nat) := [(5715, 2476), (1554, 6637), (1042, 7149), (5651, 2540), (26, 6117), (2346, 5845), (2062, 4592), (26, 4576), (3882, 4309), (3370, 4821), (26, 6624), (10, 6117), (310, 5833), (10, 8177), (14, 8177), (302, 7889), (270, 7921), (2350, 5841), (2318, 5857), (2342, 5849), (3627, 4564), (2090, 6101), (3851, 180), (2318, 176), (26, 160), (3626, 4565), (3114, 5077), (26, 2208), (7723, 468), (10, 6113), (14, 6113), (318, 4801)]
private def lf_2 : List (Nat × Nat) := [(302, 4817), (2318, 4833), (302, 6865), (531, 6636), (30, 6113), (26, 6113), (4691, 2476), (530, 6637), (2074, 6113), (4627, 2540), (1298, 6893), (1046, 6632), (1050, 4576), (1810, 6381), (1050, 6624), (42, 6081), (62, 6081), (58, 6081), (2318, 160), (1078, 7113), (2106, 6081), (342, 3753), (1046, 7145), (4374, 3753), (23, 6632), (47, 4560), (31, 4576), (31, 6112), (31, 5600), (31, 6624), (314, 5829), (298, 5845)]
private def lf_3 : List (Nat × Nat) := [(539, 4580), (539, 5604), (539, 6628), (51, 6604), (534, 6633), (302, 4305), (538, 4577), (538, 5601), (538, 6625), (566, 6601), (554, 4561), (2318, 4321), (570, 4545), (570, 5569), (570, 6593), (570, 4549), (554, 4565), (2315, 1700), (570, 5573), (570, 6597), (4154, 1985), (4158, 1985), (318, 4288), (5174, 3017), (6202, 1985), (4147, 2508), (4662, 2505), (318, 4289), (4666, 449), (4666, 1473), (4666, 2497), (1082, 5057)]
private def lf_4 : List (Nat × Nat) := [(1050, 5089), (1563, 4580), (542, 4577), (542, 5601), (542, 6625), (574, 4545), (574, 5569), (574, 6593), (1594, 4549), (1578, 4565), (1594, 6597), (5178, 961), (4670, 449), (4670, 1473), (4670, 2497), (270, 4849), (270, 4833), (270, 6897), (270, 160), (2095, 4560), (266, 5861), (266, 5877), (266, 7925), (270, 4337), (270, 4321), (267, 1716), (267, 1700)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 63 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 63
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
private theorem cert_0 : check 4 1 (extend g_0 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_0 11 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 13 (extend g_s1 10 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_s2 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 41 (extend g_s2 3 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)
  · exact good_sound (a := 10) (b := 6113) sub' (by decide)
  · exact good_sound (a := 14) (b := 6113) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 20 _ sub' cert_3
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)
  · exact sound deg 6 41 _ sub' cert_4
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 310) (b := 5833) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 62 (extend g_s1 10 11) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 5825) sub' (by decide)
  · exact sound deg 5 13 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2350) (b := 5841) sub' (by decide)
  · exact good_sound (a := 2318) (b := 5857) sub' (by decide)
  · exact good_sound (a := 318) (b := 5825) sub' (by decide)
  · exact good_sound (a := 318) (b := 5825) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 318) (b := 5825) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 62 _ sub' cert_5
  · exact good_sound (a := 318) (b := 5825) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact sound deg 4 1 _ sub' cert_0
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 310) (b := 7881) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29840

theorem PEqualNP.Outside.L_lib_29840 : let N : List (List ℕ) := [[2, 9], [3, 4], [1, 3], [4, 11], [5, 7], [6, 8], [8, 12], [5, 6], [0, 2], [2, 10], [2, 3], [4, 5], [0, 8]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29840.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
