import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30280

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [3, 11], [3, 5], [5, 12], [7, 8], [6, 13], [4, 7], [0, 8], [0, 1], [1, 10], [1, 3], [2, 3], [5, 6], [6, 14], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [44, 0, 44, 0, 1, 44, 7, 44, 15, 44, 0, 45, 19, 44, 44]), (6, [2, 46, 47, 47, 0, 47, 0, 0, 48, 3, 5, 49, 50, 51, 52]), (7, [0, 53, 54, 54, 55, 54, 54, 0, 0, 56, 57, 58, 59, 60, 61]), (7, [0, 53, 54, 54, 62, 54, 54, 0, 0, 4, 63, 58, 59, 64, 65]), (0, [0, 0, 66, 67, 68, 69, 70, 71, 68, 0, 72, 73, 74, 75, 76]), (11, [77, 77, 0, 0, 77, 78, 79, 77, 77, 77, 6, 0, 80, 81, 82]), (9, [83, 0, 84, 84, 83, 84, 84, 83, 83, 0, 0, 85, 86, 87, 88]), (7, [0, 89, 90, 90, 8, 90, 9, 0, 0, 13, 14, 91, 92, 90, 90]), (6, [55, 93, 94, 94, 0, 94, 0, 0, 95, 62, 96, 97, 98, 99, 100]), (14, [101, 102, 103, 103, 10, 103, 0, 0, 104, 105, 106, 107, 108, 103, 0]), (11, [109, 109, 0, 0, 109, 110, 79, 11, 109, 109, 109, 0, 80, 111, 112]), (12, [113, 114, 115, 115, 116, 0, 0, 12, 117, 118, 119, 120, 0, 121, 122]), (6, [123, 124, 125, 125, 0, 125, 0, 0, 126, 127, 77, 128, 129, 130, 131]), (0, [0, 0, 132, 67, 68, 132, 70, 132, 68, 0, 133, 134, 74, 132, 132]), (9, [135, 0, 136, 137, 135, 136, 138, 136, 135, 0, 0, 139, 140, 136, 136]), (7, [0, 53, 54, 54, 16, 54, 54, 0, 0, 17, 18, 58, 59, 64, 65]), (6, [55, 46, 47, 47, 0, 47, 0, 0, 95, 62, 96, 49, 50, 51, 52]), (0, [0, 0, 132, 67, 68, 132, 70, 132, 68, 0, 72, 134, 74, 132, 132]), (9, [135, 0, 136, 137, 135, 136, 138, 136, 135, 0, 0, 139, 140, 136, 136]), (7, [0, 141, 142, 142, 20, 142, 21, 0, 0, 23, 24, 143, 25, 142, 142]), (6, [55, 93, 94, 94, 0, 94, 0, 0, 95, 62, 96, 97, 98, 99, 100]), (14, [101, 144, 145, 145, 22, 145, 0, 0, 146, 105, 106, 147, 148, 145, 0]), (3, [149, 150, 151, 0, 152, 0, 153, 153, 154, 155, 156, 157, 0, 158, 159]), (0, [0, 0, 132, 67, 68, 132, 70, 132, 68, 0, 160, 134, 74, 132, 132]), (9, [135, 0, 136, 137, 135, 136, 138, 136, 135, 0, 0, 139, 140, 136, 136]), (9, [161, 0, 136, 26, 161, 136, 162, 136, 161, 0, 0, 139, 35, 136, 136]), (14, [163, 144, 145, 145, 27, 145, 0, 0, 146, 164, 165, 147, 30, 145, 0]), (3, [166, 150, 151, 0, 167, 0, 168, 28, 154, 169, 170, 157, 0, 171, 172]), (6, [173, 174, 175, 29, 0, 175, 0, 0, 176, 177, 178, 179, 180, 181, 182]), (11, [125, 125, 0, 0, 125, 183, 184, 125, 125, 125, 125, 0, 185, 186, 187]), (3, [166, 150, 151, 0, 167, 0, 188, 189, 154, 169, 170, 157, 0, 31, 33]), (5, [190, 191, 192, 193, 32, 0, 0, 194, 195, 196, 197, 198, 199, 0, 200])]
private def br_1 : List (Nat × List Nat) := [(6, [201, 202, 203, 203, 0, 204, 0, 0, 205, 206, 207, 208, 209, 203, 210]), (11, [211, 211, 0, 0, 211, 212, 213, 214, 211, 211, 211, 0, 185, 215, 34]), (12, [216, 217, 218, 218, 217, 0, 0, 219, 217, 220, 221, 217, 0, 222, 217]), (14, [163, 144, 145, 145, 36, 145, 0, 0, 146, 223, 224, 147, 39, 145, 0]), (3, [166, 150, 151, 0, 167, 0, 168, 37, 154, 225, 226, 157, 0, 171, 172]), (6, [227, 174, 175, 38, 0, 175, 0, 0, 176, 228, 178, 179, 180, 181, 182]), (11, [125, 125, 0, 0, 125, 229, 184, 125, 125, 125, 125, 0, 80, 186, 187]), (3, [166, 150, 151, 0, 167, 0, 188, 189, 154, 225, 226, 157, 0, 40, 42]), (5, [190, 191, 192, 193, 41, 0, 0, 194, 195, 230, 231, 198, 199, 0, 200]), (6, [201, 202, 203, 203, 0, 204, 0, 0, 205, 232, 233, 208, 209, 203, 210]), (11, [211, 211, 0, 0, 211, 234, 213, 214, 211, 211, 211, 0, 80, 235, 43]), (12, [216, 236, 218, 218, 236, 0, 0, 219, 236, 220, 237, 236, 0, 238, 236])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(26277, 6490), (28325, 4442), (110, 1937), (108, 1937), (366, 1681), (2156, 1937), (4204, 1937), (8300, 1937), (16492, 1937), (238, 1809), (236, 1809), (111, 144), (111, 1680), (111, 1168), (2284, 1809), (4332, 1809), (111, 24720), (111, 16528), (622, 144), (622, 1168), (8428, 1809), (16620, 1809), (24741, 8026), (27302, 4441), (750, 273), (4686, 25009), (25262, 337), (622, 401), (750, 1297), (26789, 5978), (25262, 4433), (622, 24977)]
private def lf_1 : List (Nat × Nat) := [(622, 16785), (1132, 2963), (5196, 27571), (26285, 2386), (26285, 6482), (1132, 27539), (1132, 19347), (1132, 913), (749, 3346), (27301, 5466), (4845, 3346), (1132, 25489), (1132, 17297), (24750, 1873), (24748, 1873), (26796, 1873), (28844, 1873), (110, 144), (108, 144), (366, 144), (1132, 144), (2156, 144), (4204, 144), (8300, 144), (16492, 144), (24623, 208), (24622, 2001), (24620, 2001), (24878, 1745), (25134, 208), (25644, 208), (26668, 2001)]
private def lf_2 : List (Nat × Nat) := [(28716, 2001), (236, 3859), (4300, 28467), (236, 28435), (236, 20243), (4111, 208), (4110, 2001), (4108, 4051), (228, 7963), (4366, 1745), (4622, 208), (5132, 3027), (6156, 2001), (228, 32539), (228, 24347), (1645, 2450), (2150, 6041), (108, 3987), (2406, 5785), (1644, 2451), (2148, 6043), (4204, 3987), (8300, 3987), (16492, 3987), (24741, 6490), (25262, 1361), (26789, 4442), (1260, 785), (25253, 6490), (27814, 4953), (25772, 849), (27301, 4442)]
private def lf_3 : List (Nat × Nat) := [(25772, 4945), (24750, 5969), (24748, 5969), (26796, 5969), (24622, 6097), (24620, 6097), (24878, 5841), (26668, 6097), (28716, 208), (15, 208), (14, 30705), (12, 30705), (228, 3867), (204, 30513), (270, 30449), (526, 208), (1036, 208), (2060, 30705), (228, 28443), (228, 20251), (25262, 5457), (4332, 785), (28844, 849), (24623, 4304), (25132, 4304), (25644, 4304), (15, 28912), (4324, 3867), (28836, 3931), (524, 28912), (1036, 28912), (4324, 28443)]
private def lf_4 : List (Nat × Nat) := [(4324, 20251), (5733, 2458), (2150, 1945), (100, 3995), (2406, 1689), (5732, 2459), (5220, 2971), (2148, 1947), (4196, 3995), (8292, 3995), (16484, 3995), (653, 26994), (28844, 3923), (25261, 6482), (108, 28563), (108, 20371), (28708, 4059), (28708, 3995), (47, 4304), (46, 6097), (36, 32731), (44, 6097), (4260, 28507), (302, 5841), (556, 4304), (1068, 4304), (2092, 6097), (4132, 28635), (20516, 12251), (8271, 4272), (8270, 6065), (8268, 6065)]
private def lf_5 : List (Nat × Nat) := [(100, 28571), (8526, 5809), (8780, 4272), (9292, 4272), (10316, 6065), (4196, 28571), (24652, 6065), (4332, 3859), (17037, 10610), (28716, 4051), (28716, 3987), (17037, 10578), (4621, 18898), (749, 22802), (4108, 20435), (4236, 20307), (4620, 18899), (749, 23826), (749, 30994), (25134, 4304), (25644, 5073), (526, 28912), (1036, 29681), (4709, 2458), (4708, 2459), (1677, 26994), (558, 4304), (1068, 5073), (8782, 4272), (9292, 5041), (18061, 10610), (18061, 10578)]
private def lf_6 : List (Nat × Nat) := [(1773, 22802), (5132, 19411), (1773, 30994)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 44 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 44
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
private theorem cert_0 : check 4 1 (extend g_0 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 7 (extend g_0 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 15 (extend g_0 10 8) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 20 (extend g_s1 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 21 (extend g_s1 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 23 (extend g_s1 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 24 (extend g_s1 7 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 25 (extend g_s1 7 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 24750) (b := 5969) sub' (by decide)
  · exact good_sound (a := 24748) (b := 5969) sub' (by decide)
  · exact good_sound (a := 24748) (b := 5969) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_3
  · exact good_sound (a := 24748) (b := 5969) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 23 _ sub' cert_5
  · exact sound deg 2 24 _ sub' cert_6
  · exact good_sound (a := 26796) (b := 5969) sub' (by decide)
  · exact sound deg 6 25 _ sub' cert_7
  · exact good_sound (a := 24748) (b := 5969) sub' (by decide)
  · exact good_sound (a := 24748) (b := 5969) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 1 _ sub' cert_0
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact sound deg 6 7 _ sub' cert_1
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_2
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28325) (b := 4442) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)
  · exact good_sound (a := 26277) (b := 6490) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30280

theorem PEqualNP.Outside.L_lib_30280 : let N : List (List ℕ) := [[1, 9], [3, 11], [3, 5], [5, 12], [7, 8], [6, 13], [4, 7], [0, 8], [0, 1], [1, 10], [1, 3], [2, 3], [5, 6], [6, 14], [6, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30280.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
