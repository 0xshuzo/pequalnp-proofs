import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29836

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 12 ∧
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
  a.testBit 3 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [44, 0, 0, 44, 1, 44, 38, 45, 0, 46, 44, 44, 42]), (11, [0, 47, 48, 49, 2, 49, 0, 50, 51, 52, 49, 0, 30]), (0, [0, 3, 12, 53, 21, 53, 54, 0, 0, 55, 53, 53, 56]), (2, [57, 57, 0, 0, 0, 4, 58, 57, 57, 57, 7, 9, 57]), (4, [59, 60, 5, 61, 0, 0, 0, 62, 63, 64, 65, 66, 6]), (9, [67, 67, 0, 0, 68, 69, 70, 67, 67, 0, 71, 72, 67]), (6, [0, 73, 74, 75, 75, 76, 0, 77, 78, 79, 80, 81, 0]), (10, [82, 82, 82, 83, 0, 0, 84, 82, 82, 82, 0, 8, 82]), (5, [85, 86, 87, 88, 88, 0, 0, 89, 90, 91, 87, 0, 87]), (5, [92, 93, 94, 95, 95, 0, 0, 96, 97, 98, 99, 0, 10]), (9, [100, 100, 0, 0, 68, 101, 102, 100, 100, 0, 103, 11, 100]), (4, [104, 105, 72, 106, 0, 0, 0, 107, 108, 109, 110, 111, 111]), (2, [57, 57, 0, 0, 0, 13, 58, 57, 57, 57, 16, 18, 57]), (4, [59, 60, 14, 61, 0, 0, 0, 62, 63, 64, 65, 66, 15]), (9, [67, 67, 0, 0, 112, 69, 70, 67, 67, 0, 71, 72, 67]), (6, [0, 73, 74, 75, 75, 76, 0, 77, 78, 79, 80, 81, 0]), (10, [82, 82, 82, 83, 0, 0, 84, 82, 82, 82, 0, 17, 82]), (5, [85, 86, 87, 88, 88, 0, 0, 89, 90, 91, 87, 0, 87]), (5, [92, 93, 94, 95, 95, 0, 0, 96, 97, 98, 99, 0, 19]), (9, [100, 100, 0, 0, 112, 113, 102, 100, 100, 0, 114, 20, 100]), (4, [115, 105, 72, 106, 0, 0, 0, 107, 108, 109, 110, 116, 116]), (2, [57, 57, 0, 0, 0, 22, 58, 57, 57, 57, 25, 27, 57]), (4, [117, 60, 23, 61, 0, 0, 0, 118, 63, 64, 65, 66, 24]), (9, [67, 67, 0, 0, 68, 69, 70, 67, 67, 0, 71, 72, 67]), (6, [0, 73, 74, 75, 75, 76, 0, 119, 78, 79, 80, 81, 0]), (10, [82, 82, 82, 83, 0, 0, 84, 82, 82, 82, 0, 26, 82]), (5, [120, 86, 121, 88, 88, 0, 0, 122, 90, 91, 121, 0, 121]), (5, [123, 93, 94, 95, 95, 0, 0, 124, 97, 98, 99, 0, 28]), (9, [100, 100, 0, 0, 68, 125, 102, 100, 100, 0, 126, 29, 100]), (4, [127, 105, 72, 106, 0, 0, 0, 107, 108, 109, 110, 111, 111]), (9, [31, 128, 0, 0, 68, 129, 130, 131, 132, 0, 133, 134, 128]), (1, [32, 0, 0, 34, 135, 136, 137, 138, 139, 0, 140, 141, 142])]
private def br_1 : List (Nat × List Nat) := [(6, [0, 33, 143, 144, 144, 145, 0, 146, 147, 148, 149, 150, 0]), (2, [151, 152, 0, 0, 0, 153, 154, 155, 151, 152, 156, 157, 152]), (12, [0, 0, 158, 35, 159, 160, 161, 162, 163, 164, 165, 166, 0]), (2, [36, 152, 0, 0, 0, 153, 154, 155, 37, 152, 156, 157, 152]), (6, [0, 167, 143, 168, 168, 169, 0, 170, 171, 172, 173, 174, 0]), (6, [0, 167, 143, 168, 168, 169, 0, 170, 147, 172, 173, 174, 0]), (11, [0, 175, 176, 177, 177, 177, 0, 178, 51, 179, 180, 0, 39]), (9, [40, 128, 0, 0, 68, 129, 181, 131, 132, 0, 133, 134, 128]), (4, [41, 182, 70, 183, 0, 0, 0, 184, 185, 186, 187, 188, 189]), (6, [0, 190, 143, 144, 144, 145, 0, 146, 147, 191, 149, 150, 0]), (6, [0, 192, 193, 194, 194, 195, 0, 196, 43, 197, 198, 199, 0]), (9, [200, 201, 0, 0, 202, 203, 204, 205, 132, 0, 206, 207, 201])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(3369, 4694), (3497, 4694), (4009, 4182), (3118, 4561), (3116, 4561), (3112, 5079), (3244, 4433), (3882, 4309), (3624, 4567), (3113, 4694), (2104, 4161), (3625, 4182), (2104, 4097), (2104, 4999), (2104, 5063), (281, 6758), (538, 6629), (24, 7143), (408, 6759), (280, 6887), (536, 6631), (1048, 7143), (2072, 5095), (28, 4995), (3245, 4690), (28, 7139), (28, 5059), (28, 8163), (28, 7107), (602, 6565), (1132, 4497), (88, 7079)]
private def lf_1 : List (Nat × Nat) := [(1128, 5015), (472, 6695), (344, 6823), (600, 6567), (1112, 7079), (3176, 5015), (2104, 6023), (1032, 7159), (2104, 6087), (313, 7750), (570, 7621), (345, 5670), (56, 8135), (440, 7751), (312, 7879), (568, 7623), (313, 6726), (570, 6597), (1068, 4561), (56, 7111), (440, 6727), (312, 6855), (568, 6599), (1080, 7111), (2104, 4995), (345, 4642), (2104, 5059), (345, 5666), (281, 6726), (538, 6597), (24, 7111), (156, 6979)]
private def lf_2 : List (Nat × Nat) := [(280, 6855), (536, 6599), (1048, 7111), (1261, 6674), (3117, 4690), (93, 4642), (93, 5666), (29, 6722), (1133, 6674), (25, 6758), (408, 6758), (730, 6437), (57, 7750), (89, 5670), (440, 7750), (57, 6726), (440, 6726), (89, 4642), (89, 5666), (25, 6726), (377, 4610), (345, 6690), (2361, 4674), (377, 4738), (253, 4866), (345, 7714), (377, 6658), (3245, 4178), (345, 6178), (2361, 4162), (377, 4226), (253, 4354)]
private def lf_3 : List (Nat × Nat) := [(345, 7202), (377, 6146), (377, 4098), (124, 4995), (88, 4995), (120, 4995), (252, 4867), (376, 4739), (632, 4483), (1144, 4995), (2168, 4995), (634, 4485), (377, 4614), (345, 6694), (2361, 4678), (377, 4742), (345, 7718), (377, 6662), (3243, 4180), (3243, 4176), (345, 6176), (2361, 4160), (3371, 4308), (3243, 4436), (3243, 4692), (345, 7200), (377, 6144), (122, 4485), (88, 4999), (120, 4999), (250, 4357), (376, 4743)]
private def lf_4 : List (Nat × Nat) := [(632, 4487), (1144, 4999), (2168, 4999), (2110, 4545), (2108, 4545), (2104, 4545), (2236, 4417), (2616, 4545), (3128, 4545), (2237, 4674), (30, 4545), (24, 5059), (156, 4931), (284, 4739), (536, 4545), (1048, 5059), (1385, 6678), (1385, 4630), (1642, 4501), (1640, 4503), (126, 4481), (124, 4481), (88, 4481), (120, 4481), (252, 4353), (632, 4481), (1144, 4481), (2168, 4481), (380, 4739), (253, 4610), (3245, 4946), (348, 6819)]
private def lf_5 : List (Nat × Nat) := [(2237, 4930), (381, 4738), (348, 7843), (380, 6787)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 44 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 44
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

private def g_s1 : Graph := extend g_0 8 4

private def g_s2 : Graph := extend g_s1 11 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 0 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 12 (extend g_s2 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 21 (extend g_s2 0 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 5 3 _ sub' cert_0
  · exact sound deg 5 12 _ sub' cert_1
  · exact good_sound (a := 3113) (b := 4694) sub' (by decide)
  · exact sound deg 5 21 _ sub' cert_2
  · exact good_sound (a := 3113) (b := 4694) sub' (by decide)
  · exact good_sound (a := 2104) (b := 4161) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3625) (b := 4182) sub' (by decide)
  · exact good_sound (a := 3113) (b := 4694) sub' (by decide)
  · exact good_sound (a := 3113) (b := 4694) sub' (by decide)
  · exact good_sound (a := 2104) (b := 4097) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 30 (extend g_s1 11 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3118) (b := 4561) sub' (by decide)
  · exact good_sound (a := 3116) (b := 4561) sub' (by decide)
  · exact good_sound (a := 3112) (b := 5079) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 3112) (b := 5079) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3244) (b := 4433) sub' (by decide)
  · exact good_sound (a := 3882) (b := 4309) sub' (by decide)
  · exact good_sound (a := 3624) (b := 4567) sub' (by decide)
  · exact good_sound (a := 3112) (b := 5079) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 30 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 38 (extend g_0 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 42 (extend g_0 8 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3369) (b := 4694) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3369) (b := 4694) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 3369) (b := 4694) sub' (by decide)
  · exact sound deg 5 38 _ sub' cert_4
  · exact good_sound (a := 3497) (b := 4694) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4009) (b := 4182) sub' (by decide)
  · exact good_sound (a := 3369) (b := 4694) sub' (by decide)
  · exact good_sound (a := 3369) (b := 4694) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_5

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29836

theorem PEqualNP.Outside.L_lib_29836 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 4], [4, 10], [5, 6], [6, 11], [0, 12], [1, 2, 8], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29836.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
