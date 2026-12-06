import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30226

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [33, 1, 0, 34, 30, 35, 31, 36, 0, 0, 37, 38, 39, 32]), (2, [40, 2, 0, 0, 0, 41, 27, 42, 43, 44, 28, 45, 46, 29]), (12, [3, 47, 4, 47, 0, 0, 48, 7, 16, 47, 47, 47, 0, 49]), (5, [0, 50, 51, 50, 51, 0, 0, 52, 53, 51, 50, 50, 50, 51]), (10, [54, 55, 0, 0, 56, 57, 58, 59, 55, 60, 0, 5, 6, 61]), (3, [62, 63, 64, 0, 0, 65, 66, 67, 68, 64, 63, 0, 69, 70]), (11, [71, 72, 73, 73, 0, 74, 75, 76, 77, 73, 72, 0, 0, 78]), (5, [0, 50, 79, 50, 79, 0, 0, 8, 80, 79, 50, 50, 50, 79]), (0, [0, 0, 81, 9, 81, 81, 81, 0, 82, 81, 10, 11, 13, 81]), (10, [83, 84, 0, 0, 85, 86, 87, 88, 84, 89, 0, 90, 91, 92]), (1, [93, 0, 0, 94, 95, 96, 97, 98, 99, 100, 0, 101, 102, 103]), (3, [104, 105, 12, 0, 0, 106, 107, 108, 105, 109, 105, 0, 110, 111]), (10, [112, 84, 0, 0, 113, 114, 87, 88, 84, 115, 0, 64, 91, 92]), (11, [116, 117, 14, 117, 0, 118, 119, 120, 117, 121, 117, 0, 0, 122]), (10, [123, 84, 0, 0, 124, 125, 87, 88, 84, 126, 0, 15, 127, 92]), (3, [128, 129, 64, 0, 0, 130, 131, 132, 129, 64, 129, 0, 128, 133]), (5, [0, 50, 134, 50, 134, 0, 0, 17, 22, 134, 50, 50, 50, 134]), (10, [83, 135, 0, 0, 136, 137, 138, 139, 18, 135, 0, 20, 21, 140]), (0, [0, 0, 84, 84, 84, 84, 84, 0, 141, 84, 19, 84, 84, 84]), (1, [93, 0, 0, 142, 95, 96, 97, 98, 99, 100, 0, 143, 144, 103]), (3, [62, 109, 145, 0, 0, 146, 147, 67, 68, 145, 109, 0, 148, 149]), (11, [71, 121, 150, 150, 0, 151, 152, 76, 77, 150, 121, 0, 0, 153]), (10, [154, 155, 0, 0, 136, 137, 156, 157, 23, 155, 0, 25, 26, 158]), (6, [0, 0, 159, 159, 159, 159, 0, 160, 161, 159, 24, 159, 159, 159]), (1, [162, 0, 0, 163, 164, 165, 166, 167, 168, 169, 0, 170, 171, 172]), (3, [62, 173, 145, 0, 0, 174, 175, 67, 68, 145, 173, 0, 148, 176]), (11, [71, 177, 150, 150, 0, 178, 179, 76, 77, 150, 177, 0, 0, 180]), (13, [181, 182, 183, 182, 183, 0, 0, 184, 185, 183, 182, 182, 182, 0]), (1, [186, 0, 0, 187, 188, 189, 190, 191, 192, 193, 0, 194, 195, 196]), (4, [197, 198, 199, 198, 0, 0, 200, 201, 202, 199, 198, 198, 198, 0]), (2, [40, 203, 0, 0, 0, 41, 204, 42, 43, 203, 203, 45, 46, 205]), (13, [181, 206, 185, 206, 185, 0, 0, 184, 185, 206, 206, 206, 206, 0])]
private def br_1 : List (Nat × List Nat) := [(4, [197, 207, 202, 207, 0, 0, 208, 201, 202, 207, 207, 207, 207, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(385, 15998), (6569, 9814), (417, 15966), (384, 15999), (7593, 8790), (6561, 9822), (4513, 11870), (389, 15994), (421, 15962), (388, 15995), (260, 16123), (1339, 516), (6565, 9818), (4517, 11866), (437, 7690), (437, 7754), (437, 15946), (8661, 7722), (7435, 8756), (436, 7691), (308, 7819), (1283, 6668), (1282, 6668), (1331, 6668), (1315, 6668), (1346, 6668), (1410, 6668), (445, 1538), (9538, 6668), (397, 15986), (437, 1546), (3379, 524)]
private def lf_1 : List (Nat × Nat) := [(429, 15954), (437, 1610), (396, 15987), (268, 16115), (3379, 4620), (437, 9802), (2445, 13938), (437, 3594), (5427, 2572), (2477, 13906), (437, 3658), (2444, 13939), (2316, 14067), (437, 11850), (7562, 8756), (308, 7818), (7562, 8821), (309, 7818), (444, 1539), (1282, 14973), (9554, 6701), (1442, 14941), (1346, 14909), (1410, 14973), (317, 1538), (7554, 8829), (5506, 10877), (9538, 6717), (444, 515), (6538, 9845), (8530, 7725), (418, 15965)]
private def lf_2 : List (Nat × Nat) := [(322, 15933), (386, 15997), (258, 15997), (444, 514), (6530, 9853), (4482, 11901), (8514, 7741), (436, 1547), (1290, 14965), (1450, 14933), (1354, 14901), (1418, 14965), (436, 1546), (5514, 10869), (9546, 6709), (1283, 524), (1331, 524), (1315, 524), (268, 1538), (436, 3595), (3338, 12917), (3498, 12885), (3402, 12853), (3466, 12917), (436, 3594), (11594, 4661), (1283, 2572), (1331, 2572), (1315, 2572), (2316, 1538), (5506, 2572), (11602, 4653)]
private def lf_3 : List (Nat × Nat) := [(1290, 12917), (1450, 12885), (1354, 12853), (1418, 12917), (9546, 4661), (7434, 8756), (444, 1538), (6412, 9971), (6412, 1763), (444, 1603), (6412, 1666), (444, 9795), (8533, 7850), (6410, 9845), (6402, 9853), (4354, 11901), (7426, 524), (428, 15955), (436, 1611), (4364, 12019), (436, 9803), (5378, 2572), (2476, 13907), (436, 3659), (436, 11851), (316, 1667), (316, 1538), (316, 1731), (316, 1666), (316, 9923), (1282, 14972), (8660, 7723)]
private def lf_4 : List (Nat × Nat) := [(8532, 7851), (259, 15996), (6410, 9844), (6412, 8947), (290, 15964), (316, 707), (386, 15996), (258, 15996), (316, 514), (6402, 9852), (4354, 11900), (316, 8899), (308, 1546), (300, 16083), (308, 1739), (308, 9931), (308, 3594), (2348, 14035), (308, 3787), (308, 11979), (8597, 7786), (453, 15898), (7467, 8724), (8596, 7787), (8468, 7915), (259, 1540), (315, 1540), (307, 1540), (291, 1540), (322, 1540), (386, 1540), (258, 1540)]
private def lf_5 : List (Nat × Nat) := [(1284, 514), (2355, 1540), (4403, 1540), (8514, 1540), (405, 7786), (8613, 7706), (7467, 532), (8613, 7770), (404, 7787), (276, 7915), (433, 1542), (433, 1606), (433, 9798), (449, 15902), (8609, 7710), (8609, 7774)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 33 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 33
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 8 1

private def g_s2 : Graph := extend g_s1 2 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 4 (extend g_s2 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 7 (extend g_s2 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 16 (extend g_s2 12 8) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact sound deg 3 4 _ sub' cert_1
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 437) (b := 7754) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_2
  · exact sound deg 5 16 _ sub' cert_3
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 437) (b := 15946) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 27 (extend g_s1 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 28 (extend g_s1 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 29 (extend g_s1 2 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15994) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 421) (b := 15962) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_4
  · exact good_sound (a := 388) (b := 15995) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 1339) (b := 516) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_5
  · exact good_sound (a := 6565) (b := 9818) sub' (by decide)
  · exact good_sound (a := 4517) (b := 11866) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 30 (extend g_0 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 31 (extend g_0 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 32 (extend g_0 8 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 385) (b := 15998) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 6569) (b := 9814) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_7
  · exact good_sound (a := 417) (b := 15966) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_8
  · exact good_sound (a := 384) (b := 15999) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 7593) (b := 8790) sub' (by decide)
  · exact good_sound (a := 6561) (b := 9822) sub' (by decide)
  · exact good_sound (a := 4513) (b := 11870) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_9

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30226

theorem PEqualNP.Outside.L_lib_30226 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30226.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
