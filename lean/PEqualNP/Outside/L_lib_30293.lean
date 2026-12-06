import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30293

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 14], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 8 && b.testBit 9 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 40, 2, 40, 0, 0, 41, 6, 21, 40, 40, 40, 0, 42, 43]), (5, [0, 44, 45, 44, 45, 0, 0, 46, 45, 44, 44, 44, 44, 47, 48]), (8, [49, 3, 0, 50, 51, 52, 53, 54, 0, 0, 55, 56, 57, 58, 59]), (10, [60, 61, 0, 0, 62, 63, 64, 65, 61, 66, 0, 4, 5, 67, 68]), (3, [69, 70, 71, 0, 0, 72, 73, 74, 75, 71, 70, 0, 76, 77, 78]), (11, [79, 80, 81, 81, 0, 82, 83, 84, 85, 81, 80, 0, 0, 86, 87]), (5, [0, 44, 88, 44, 88, 0, 0, 7, 88, 44, 44, 44, 44, 89, 90]), (10, [91, 92, 0, 0, 93, 94, 95, 8, 12, 92, 0, 19, 20, 96, 97]), (0, [0, 0, 98, 98, 98, 98, 99, 0, 98, 9, 10, 100, 101, 102, 103]), (8, [49, 104, 0, 105, 106, 107, 108, 54, 0, 0, 109, 110, 111, 112, 113]), (1, [114, 0, 0, 115, 116, 117, 118, 119, 11, 120, 0, 121, 122, 123, 124]), (8, [49, 125, 0, 105, 126, 107, 127, 54, 0, 0, 109, 110, 111, 128, 129]), (0, [0, 0, 130, 13, 130, 130, 131, 0, 130, 14, 15, 17, 18, 132, 133]), (8, [49, 134, 0, 105, 135, 107, 136, 54, 0, 0, 137, 110, 111, 138, 139]), (8, [49, 134, 0, 105, 135, 107, 136, 54, 0, 0, 137, 110, 111, 138, 139]), (1, [114, 0, 0, 115, 116, 117, 118, 119, 16, 120, 0, 121, 122, 123, 124]), (8, [49, 125, 0, 105, 140, 107, 127, 54, 0, 0, 137, 110, 111, 141, 142]), (8, [49, 134, 0, 105, 135, 107, 136, 54, 0, 0, 137, 110, 111, 138, 139]), (8, [49, 134, 0, 105, 135, 107, 136, 54, 0, 0, 137, 110, 111, 138, 139]), (3, [69, 143, 75, 0, 0, 144, 145, 74, 75, 143, 143, 0, 146, 147, 148]), (11, [79, 149, 85, 85, 0, 150, 151, 84, 85, 149, 149, 0, 0, 152, 153]), (10, [154, 66, 0, 0, 155, 156, 157, 158, 22, 66, 0, 38, 39, 159, 160]), (1, [161, 0, 0, 23, 162, 163, 164, 165, 30, 166, 0, 36, 37, 167, 168]), (2, [169, 24, 0, 0, 0, 170, 26, 171, 172, 27, 173, 174, 175, 28, 29]), (8, [49, 25, 0, 176, 177, 52, 178, 54, 0, 0, 137, 179, 180, 181, 182]), (6, [0, 0, 183, 183, 183, 183, 0, 184, 185, 183, 186, 183, 183, 183, 183]), (14, [187, 188, 189, 188, 189, 0, 0, 190, 189, 188, 191, 188, 188, 189, 0]), (8, [49, 192, 0, 193, 177, 52, 178, 54, 0, 0, 137, 179, 180, 181, 182]), (4, [194, 195, 196, 195, 0, 0, 197, 198, 196, 195, 199, 195, 195, 0, 200]), (13, [201, 202, 203, 202, 203, 0, 204, 205, 203, 202, 206, 202, 202, 0, 0]), (8, [49, 31, 0, 207, 32, 52, 33, 54, 0, 0, 137, 179, 180, 34, 35]), (6, [0, 0, 208, 208, 208, 208, 0, 184, 185, 208, 209, 208, 208, 208, 208])]
private def br_1 : List (Nat × List Nat) := [(2, [169, 177, 0, 0, 0, 170, 210, 171, 172, 211, 212, 174, 175, 213, 214]), (14, [187, 215, 189, 216, 189, 0, 0, 190, 189, 216, 217, 216, 216, 189, 0]), (4, [194, 218, 196, 219, 0, 0, 220, 198, 196, 219, 221, 219, 219, 0, 222]), (13, [201, 223, 203, 224, 203, 0, 225, 205, 203, 224, 226, 224, 224, 0, 0]), (3, [227, 70, 228, 0, 0, 229, 73, 230, 228, 70, 231, 0, 232, 77, 78]), (11, [233, 80, 234, 234, 0, 235, 83, 236, 234, 80, 237, 0, 0, 86, 87]), (3, [69, 70, 75, 0, 0, 72, 73, 74, 75, 70, 70, 0, 238, 77, 78]), (11, [79, 80, 85, 85, 0, 82, 83, 84, 85, 80, 80, 0, 0, 86, 87])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(437, 7690), (437, 7754), (437, 32330), (437, 24138), (25045, 7722), (308, 7819), (436, 7691), (8500, 7819), (16692, 7819), (385, 32382), (6569, 26198), (433, 7694), (417, 32350), (449, 7694), (384, 32383), (7593, 25174), (6561, 26206), (4513, 28254), (8609, 7694), (16801, 7694), (1283, 6668), (1282, 6668), (1331, 6668), (1315, 6668), (1346, 6668), (1410, 6668), (445, 1538), (9507, 6668), (17730, 6668), (397, 32370), (437, 1546), (3379, 524)]
private def lf_1 : List (Nat × Nat) := [(429, 32338), (437, 1610), (396, 32371), (268, 32499), (3379, 4620), (437, 26186), (437, 17994), (2445, 30322), (437, 3594), (5427, 2572), (2477, 30290), (437, 3658), (2444, 30323), (2316, 30451), (437, 28234), (437, 20042), (308, 7818), (8500, 7818), (16692, 7818), (444, 1539), (444, 1538), (6540, 26227), (6540, 1635), (444, 1603), (444, 26179), (444, 17987), (317, 1666), (381, 1666), (2365, 1666), (4413, 1666), (8509, 1666), (16701, 1666)]
private def lf_2 : List (Nat × Nat) := [(1410, 31357), (6536, 26231), (26066, 6701), (416, 32351), (1474, 31293), (1408, 31359), (6528, 26239), (4480, 28287), (26050, 6717), (17858, 14909), (444, 515), (1333, 6794), (6540, 25203), (25949, 674), (444, 579), (1341, 642), (444, 514), (1341, 6786), (1341, 4738), (444, 25155), (444, 16963), (258, 32381), (24914, 7725), (322, 32317), (24898, 7741), (16706, 15933), (309, 7818), (373, 7818), (8501, 7818), (16693, 7818), (1282, 31357), (25938, 6701)]
private def lf_3 : List (Nat × Nat) := [(1346, 31293), (1280, 31487), (25922, 6717), (17730, 14909), (1329, 6798), (9505, 6798), (17697, 6798), (436, 1546), (428, 32339), (436, 1611), (4492, 28275), (436, 26187), (436, 17995), (436, 3594), (2476, 30291), (436, 3659), (436, 28235), (436, 20043), (6412, 1667), (6412, 26355), (6412, 1763), (445, 1602), (6412, 1666), (445, 26178), (445, 17986), (6412, 643), (6412, 25331), (6412, 739), (445, 578), (6412, 642), (445, 514), (445, 25154)]
private def lf_4 : List (Nat × Nat) := [(445, 16962), (389, 32378), (421, 32346), (388, 32379), (260, 32507), (1284, 31483), (6404, 26363), (4356, 28411), (441, 1542), (433, 1542), (449, 1542), (6400, 26367), (4352, 28415), (8609, 1542), (16801, 1542), (1282, 31356), (25044, 7723), (24916, 7851), (6410, 26228), (24981, 7786), (453, 32282), (24852, 7915), (24980, 7787), (25876, 6891), (1282, 516), (315, 516), (405, 7786), (8613, 7706), (276, 7915), (8613, 7770), (404, 7787), (1300, 6891)]
private def lf_5 : List (Nat × Nat) := [(8613, 24154), (8597, 7786), (16805, 15898), (8468, 7915), (16805, 15962), (8596, 7787), (9492, 6891), (6408, 26359), (258, 31356), (258, 32380), (433, 1606), (307, 516), (307, 1540), (433, 26182), (433, 17990), (449, 32286), (322, 31260), (322, 32284), (8609, 7710), (8483, 6684), (8609, 7774), (8483, 7708), (8609, 24158), (16801, 15902), (16675, 14876), (16801, 15966), (16675, 15900), (397, 31346), (268, 31475), (429, 31314), (396, 31347), (1292, 31475)]
private def lf_6 : List (Nat × Nat) := [(4364, 27379), (2445, 29298), (2316, 29427), (2477, 29266), (2444, 29299), (3340, 29427), (4364, 28403)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 40 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 40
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
private theorem cert_0 : check 2 1 (extend g_0 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 2 (extend g_0 12 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_0 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 21 (extend g_0 12 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact sound deg 4 2 _ sub' cert_1
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 437) (b := 7754) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_2
  · exact sound deg 6 21 _ sub' cert_3
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact good_sound (a := 437) (b := 7690) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 437) (b := 32330) sub' (by decide)
  · exact good_sound (a := 437) (b := 24138) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30293

theorem PEqualNP.Outside.L_lib_30293 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 14], [5, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30293.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
