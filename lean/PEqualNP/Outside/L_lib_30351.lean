import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30351

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[8, 10], [0, 6], [3, 11], [4, 13], [5, 14], [0, 1], [0, 7], [0, 10], [9, 10], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [1, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 10 ∧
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
  a.testBit 0 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 44, 0, 0, 45, 40, 46, 47, 41, 42, 0, 48, 49, 43, 50]), (12, [51, 2, 51, 0, 0, 52, 3, 23, 51, 51, 36, 51, 0, 53, 39]), (14, [54, 0, 54, 55, 55, 0, 56, 57, 54, 54, 55, 54, 54, 55, 0]), (14, [54, 0, 54, 58, 58, 0, 4, 59, 54, 54, 58, 54, 54, 58, 0]), (4, [60, 5, 60, 61, 0, 0, 14, 62, 60, 60, 61, 60, 60, 61, 0]), (9, [63, 64, 0, 65, 66, 67, 6, 9, 63, 0, 0, 12, 13, 68, 69]), (1, [0, 0, 70, 70, 70, 70, 0, 71, 7, 8, 70, 70, 70, 70, 70]), (0, [0, 72, 73, 74, 75, 76, 77, 78, 0, 79, 0, 80, 81, 82, 83]), (8, [84, 85, 86, 87, 88, 89, 90, 91, 0, 0, 0, 92, 93, 94, 95]), (1, [0, 0, 96, 96, 96, 96, 0, 97, 10, 11, 96, 96, 96, 96, 96]), (0, [0, 72, 98, 74, 75, 76, 99, 78, 0, 100, 0, 101, 102, 82, 83]), (8, [84, 85, 103, 87, 88, 89, 104, 91, 0, 0, 0, 105, 106, 94, 95]), (2, [107, 108, 0, 0, 109, 110, 111, 112, 107, 107, 113, 0, 114, 115, 116]), (11, [117, 118, 117, 0, 119, 120, 121, 122, 117, 117, 123, 0, 0, 124, 125]), (9, [63, 64, 0, 126, 127, 67, 15, 18, 63, 0, 0, 21, 22, 68, 128]), (1, [0, 0, 70, 70, 70, 70, 0, 71, 16, 17, 70, 70, 70, 70, 70]), (0, [0, 72, 73, 129, 130, 76, 77, 78, 0, 79, 0, 80, 81, 82, 131]), (8, [84, 85, 86, 132, 133, 89, 90, 91, 0, 0, 0, 92, 93, 94, 134]), (1, [0, 0, 96, 96, 96, 96, 0, 97, 19, 20, 96, 96, 96, 96, 96]), (0, [0, 72, 98, 129, 130, 76, 99, 78, 0, 100, 0, 101, 102, 82, 131]), (8, [84, 85, 103, 132, 133, 89, 104, 91, 0, 0, 0, 105, 106, 94, 134]), (2, [107, 108, 0, 0, 109, 110, 135, 136, 107, 107, 137, 0, 138, 115, 139]), (11, [117, 118, 117, 0, 119, 120, 140, 122, 117, 117, 123, 0, 0, 124, 141]), (14, [54, 0, 54, 142, 142, 0, 24, 30, 54, 54, 142, 54, 54, 142, 0]), (9, [63, 64, 0, 143, 144, 67, 145, 25, 63, 0, 0, 28, 29, 68, 146]), (1, [0, 0, 96, 96, 96, 96, 0, 147, 26, 27, 96, 96, 96, 96, 96]), (0, [0, 72, 148, 149, 150, 76, 99, 78, 0, 100, 0, 151, 152, 82, 153]), (8, [84, 85, 154, 155, 156, 89, 104, 91, 0, 0, 0, 157, 158, 94, 159]), (2, [107, 108, 0, 0, 109, 110, 135, 136, 107, 107, 137, 0, 160, 115, 161]), (11, [117, 118, 117, 0, 119, 120, 140, 162, 117, 117, 163, 0, 0, 124, 164]), (9, [63, 165, 0, 143, 144, 67, 166, 31, 63, 0, 0, 34, 35, 68, 146]), (5, [0, 0, 167, 167, 167, 0, 168, 169, 32, 33, 167, 167, 167, 167, 167])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 170, 171, 149, 150, 172, 173, 174, 0, 175, 0, 176, 177, 178, 179]), (8, [84, 180, 181, 155, 156, 182, 183, 184, 0, 0, 0, 185, 186, 187, 188]), (2, [107, 189, 0, 0, 109, 110, 190, 136, 107, 107, 137, 0, 160, 115, 161]), (11, [117, 191, 117, 0, 119, 120, 192, 162, 117, 117, 163, 0, 0, 124, 164]), (9, [63, 193, 0, 194, 195, 67, 196, 197, 63, 0, 0, 37, 38, 68, 198]), (2, [107, 199, 0, 0, 109, 110, 135, 136, 107, 107, 137, 0, 200, 115, 161]), (11, [117, 201, 117, 0, 119, 120, 140, 162, 117, 117, 202, 0, 0, 124, 164]), (4, [60, 203, 60, 204, 0, 0, 205, 206, 60, 60, 204, 60, 60, 204, 0]), (13, [207, 208, 207, 207, 0, 0, 209, 210, 207, 207, 211, 212, 213, 0, 214]), (0, [0, 215, 216, 217, 218, 76, 219, 220, 0, 221, 0, 222, 223, 82, 224]), (8, [84, 225, 226, 227, 228, 89, 229, 230, 0, 0, 0, 231, 232, 94, 233]), (3, [234, 235, 234, 0, 0, 236, 237, 238, 234, 234, 239, 240, 241, 0, 242])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(829, 1218), (9005, 17618), (829, 1216), (829, 1152), (9005, 23762), (9005, 21714), (829, 17602), (6917, 25850), (6949, 25818), (15141, 17626), (23317, 9450), (6919, 25624), (6919, 25816), (6919, 25752), (6981, 25624), (6981, 25752), (6933, 9450), (6981, 9240), (6981, 9368), (769, 31998), (771, 31964), (795, 7364), (787, 7364), (801, 31966), (8993, 23774), (17155, 7364), (833, 31806), (833, 31934), (3, 31964), (6213, 26426), (27, 7364), (19, 7364)]
private def lf_1 : List (Nat × Nat) := [(33, 32734), (65, 32574), (129, 32574), (577, 32062), (6209, 26430), (4161, 28478), (8225, 24542), (16387, 7364), (257, 32510), (259, 31964), (6469, 26170), (283, 7364), (275, 7364), (289, 32478), (321, 32318), (385, 32318), (6465, 26174), (4417, 28222), (8481, 24286), (16643, 7364), (897, 31806), (6981, 25786), (6213, 26554), (65, 32702), (641, 32062), (6209, 26558), (4161, 28606), (6469, 26298), (321, 32446), (6465, 26302), (4417, 28350), (773, 25850)]
private def lf_2 : List (Nat × Nat) := [(775, 25816), (11049, 17622), (805, 25818), (2843, 1220), (2843, 1156), (2843, 1028), (2843, 5316), (8997, 17626), (17189, 9434), (2821, 25850), (2823, 25816), (13097, 19670), (2853, 25818), (4891, 3268), (4929, 3204), (4929, 3076), (11045, 17626), (19237, 9434), (825, 7364), (817, 7364), (17155, 15580), (57, 7364), (49, 7364), (16387, 15580), (313, 7364), (305, 7364), (16643, 15580), (2873, 1220), (2873, 1156), (2873, 1028), (2873, 5316), (17159, 9432)]
private def lf_3 : List (Nat × Nat) := [(4921, 3268), (19207, 9432), (7045, 25624), (825, 7300), (817, 7300), (833, 7300), (17155, 7300), (23381, 9386), (6277, 26426), (57, 7300), (49, 7300), (6273, 26430), (4225, 28478), (16387, 7300), (6533, 26170), (313, 7300), (305, 7300), (6529, 26174), (4481, 28222), (16643, 7300), (2873, 5252), (2873, 17606), (4921, 3204), (4993, 3076), (4921, 19654), (771, 31900), (833, 31900), (897, 31804), (23319, 9448), (23319, 9384), (3, 32700), (6277, 26424)]
private def lf_4 : List (Nat × Nat) := [(33, 31966), (65, 32700), (129, 32572), (641, 32060), (6273, 26428), (4225, 28476), (8225, 23774), (16387, 16316), (259, 32444), (6533, 26168), (289, 31966), (321, 32444), (385, 32316), (6529, 26172), (4481, 28220), (8481, 23774), (16643, 16060), (775, 25752), (837, 25752), (2823, 25752), (2885, 25752), (771, 7172), (825, 7172), (817, 7172), (833, 7172), (897, 7172), (17155, 7172), (2873, 1222), (2873, 5124), (4921, 3270), (4921, 3076), (23333, 9434)]
private def lf_5 : List (Nat × Nat) := [(23303, 9240), (23303, 9432), (23303, 9368), (8973, 1250), (6965, 9418), (6965, 9416), (6965, 9352), (6965, 9224), (11021, 1250), (13069, 1250), (6965, 25802), (3, 1792), (61, 1792), (57, 1792), (49, 1792), (65, 1792), (129, 1792), (573, 1280), (2105, 1792), (4153, 1792), (16387, 1792), (259, 1536), (317, 1536), (313, 1536), (305, 1536), (321, 1536), (385, 1536), (2361, 1536), (4409, 1536), (16643, 1536), (781, 25842), (6965, 1226)]
private def lf_6 : List (Nat × Nat) := [(813, 25810), (6965, 1224), (6965, 1160), (6965, 1032), (2829, 25842), (4877, 25842), (6965, 17610)]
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 3 (extend g_s1 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 23 (extend g_s1 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 36 (extend g_s1 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 39 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6917) (b := 25850) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 6917) (b := 25850) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6949) (b := 25818) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_1
  · exact sound deg 5 23 _ sub' cert_2
  · exact good_sound (a := 6917) (b := 25850) sub' (by decide)
  · exact good_sound (a := 6917) (b := 25850) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_3
  · exact good_sound (a := 6917) (b := 25850) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15141) (b := 17626) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 40 (extend g_0 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 41 (extend g_0 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 42 (extend g_0 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 43 (extend g_0 10 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 829) (b := 1218) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9005) (b := 17618) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_5
  · exact good_sound (a := 829) (b := 1216) sub' (by decide)
  · exact good_sound (a := 829) (b := 1152) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_6
  · exact sound deg 2 42 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 9005) (b := 23762) sub' (by decide)
  · exact good_sound (a := 9005) (b := 21714) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_8
  · exact good_sound (a := 829) (b := 17602) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30351

theorem PEqualNP.Outside.L_lib_30351 : let N : List (List ℕ) := [[8, 10], [0, 6], [3, 11], [4, 13], [5, 14], [0, 1], [0, 7], [0, 10], [9, 10], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [1, 5]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30351.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
