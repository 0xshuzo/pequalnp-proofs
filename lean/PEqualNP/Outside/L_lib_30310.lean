import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30310

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [7, 12], [1, 3], [1, 10], [5, 13], [0, 2], [2, 8], [4, 5], [3, 9], [2, 3], [1, 11], [1, 7], [4, 7], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 7 ∧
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
  a.testBit 1 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(7, [46, 1, 44, 47, 0, 0, 48, 0, 49, 50, 51, 52, 45, 53]), (5, [0, 2, 0, 54, 40, 0, 55, 56, 57, 58, 59, 60, 41, 42]), (9, [61, 61, 0, 0, 61, 3, 61, 6, 61, 0, 11, 31, 61, 61]), (12, [4, 62, 63, 64, 0, 65, 66, 0, 67, 68, 69, 70, 0, 5]), (13, [0, 71, 72, 73, 74, 0, 75, 74, 76, 77, 78, 79, 71, 0]), (4, [80, 81, 82, 83, 0, 0, 84, 85, 86, 87, 88, 89, 81, 0]), (13, [0, 71, 90, 91, 71, 0, 7, 8, 10, 92, 93, 94, 71, 0]), (0, [0, 95, 0, 96, 95, 97, 0, 97, 98, 99, 100, 101, 95, 95]), (12, [74, 62, 63, 64, 0, 65, 102, 0, 103, 68, 69, 70, 0, 9]), (4, [80, 81, 82, 83, 0, 0, 84, 85, 86, 87, 88, 89, 81, 0]), (6, [104, 104, 0, 105, 104, 106, 0, 106, 0, 107, 108, 109, 104, 104]), (13, [0, 71, 90, 110, 71, 0, 12, 13, 15, 92, 16, 27, 71, 0]), (0, [0, 95, 0, 96, 95, 97, 0, 97, 98, 99, 100, 101, 95, 95]), (12, [74, 62, 63, 111, 0, 65, 102, 0, 103, 68, 112, 113, 0, 14]), (4, [80, 81, 82, 114, 0, 0, 84, 85, 86, 87, 115, 116, 81, 0]), (6, [104, 104, 0, 105, 104, 106, 0, 106, 0, 117, 108, 109, 104, 104]), (8, [118, 119, 17, 0, 119, 118, 118, 118, 0, 0, 22, 120, 119, 119]), (2, [121, 0, 0, 0, 18, 121, 121, 121, 121, 121, 122, 123, 19, 20]), (12, [78, 62, 63, 124, 0, 65, 125, 0, 126, 68, 127, 128, 0, 129]), (1, [130, 0, 131, 132, 133, 134, 135, 0, 136, 137, 138, 139, 0, 140]), (4, [141, 142, 82, 143, 0, 0, 144, 21, 145, 87, 146, 147, 142, 0]), (12, [78, 62, 63, 124, 0, 65, 125, 0, 126, 68, 127, 128, 0, 85]), (2, [121, 0, 0, 0, 23, 121, 121, 121, 121, 121, 122, 123, 24, 25]), (12, [78, 62, 63, 124, 0, 65, 125, 0, 148, 68, 127, 128, 0, 129]), (1, [130, 0, 131, 132, 133, 134, 135, 0, 149, 137, 138, 139, 0, 140]), (4, [141, 142, 82, 143, 0, 0, 144, 26, 145, 87, 146, 147, 142, 0]), (12, [78, 62, 63, 124, 0, 65, 125, 0, 148, 68, 127, 128, 0, 85]), (12, [79, 62, 63, 111, 0, 65, 150, 0, 151, 68, 152, 28, 0, 30]), (2, [128, 0, 0, 0, 128, 128, 128, 128, 128, 128, 122, 153, 29, 128]), (1, [154, 0, 131, 132, 155, 134, 156, 0, 157, 137, 158, 139, 0, 159]), (4, [80, 81, 82, 114, 0, 0, 84, 85, 86, 87, 115, 116, 81, 0]), (13, [0, 71, 90, 160, 71, 0, 32, 33, 35, 92, 161, 36, 71, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 95, 0, 96, 95, 97, 0, 97, 98, 99, 100, 101, 95, 95]), (12, [74, 62, 63, 162, 0, 65, 102, 0, 103, 68, 163, 113, 0, 34]), (4, [80, 81, 82, 164, 0, 0, 84, 85, 86, 87, 165, 116, 81, 0]), (6, [104, 104, 0, 105, 104, 106, 0, 106, 0, 166, 108, 109, 104, 104]), (12, [79, 62, 63, 162, 0, 65, 150, 0, 151, 68, 163, 37, 0, 39]), (2, [128, 0, 0, 0, 128, 128, 128, 128, 128, 128, 122, 153, 38, 128]), (1, [154, 0, 131, 167, 155, 134, 156, 0, 157, 137, 158, 139, 0, 159]), (4, [80, 81, 82, 164, 0, 0, 84, 85, 86, 87, 165, 116, 81, 0]), (12, [168, 62, 63, 169, 0, 170, 171, 0, 172, 68, 173, 174, 0, 175]), (1, [176, 0, 177, 178, 179, 180, 181, 0, 182, 183, 184, 185, 0, 186]), (4, [187, 142, 188, 189, 0, 0, 190, 43, 191, 192, 193, 194, 142, 0]), (12, [168, 62, 63, 169, 0, 170, 171, 0, 172, 68, 173, 174, 0, 85]), (5, [0, 195, 0, 54, 195, 0, 55, 56, 57, 58, 59, 60, 195, 196]), (1, [197, 0, 177, 198, 199, 200, 201, 0, 202, 183, 203, 204, 0, 205])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4150, 4041), (4150, 3208), (4150, 4040), (4150, 3976), (4150, 3720), (4150, 3200), (4150, 2176), (4150, 12233), (12311, 3240), (12311, 4072), (12311, 160), (12311, 4008), (12311, 3752), (12311, 3232), (12311, 2208), (13139, 3244), (4098, 12285), (4102, 12281), (4106, 9201), (4130, 12253), (4962, 11421), (4898, 11485), (4614, 11769), (5122, 9201), (6146, 9201), (12306, 4077), (4963, 11420), (4103, 11416), (4103, 8336), (4103, 12248), (4103, 12184), (4103, 11928)]
private def lf_1 : List (Nat × Nat) := [(4103, 11408), (4103, 10384), (12322, 4061), (4114, 4077), (4118, 4073), (4122, 993), (12322, 4060), (12322, 144), (12322, 3996), (4630, 3561), (5138, 993), (6162, 993), (12310, 4073), (12314, 993), (12822, 3561), (13330, 993), (14354, 993), (12307, 3244), (12374, 3241), (12374, 161), (12374, 4009), (12374, 3753), (12374, 3233), (12374, 2209), (4166, 8336), (4362, 8336), (12371, 3244), (13078, 3305), (12570, 225), (12570, 737), (12570, 3297), (12570, 2273)]
private def lf_2 : List (Nat × Nat) := [(12314, 4065), (4106, 12273), (5122, 8336), (6146, 8336), (4122, 4065), (12322, 3216), (12322, 2192), (12570, 3809), (13330, 481), (12627, 3244), (13330, 2529), (13330, 997), (12635, 3236), (13330, 3045), (4106, 12277), (4166, 11408), (4358, 11408), (5122, 9205), (6146, 9205), (13314, 1013), (7, 11408), (6, 12281), (10, 16373), (9234, 5093), (34, 16349), (70, 11408), (262, 11408), (518, 11769), (1026, 13301), (2050, 13301), (9218, 5109), (4443, 11428)]
private def lf_3 : List (Nat × Nat) := [(4114, 12269), (4122, 12261), (4442, 11429), (4378, 11493), (5138, 9189), (6162, 9189), (4362, 11509), (266, 15605), (4166, 10384), (4362, 10384), (5122, 10384), (12635, 2212), (7, 10384), (10258, 5093), (70, 10384), (266, 14581), (1026, 15349), (10242, 5109), (12314, 3041), (13330, 3041), (4106, 11249), (5122, 11249), (4122, 3041), (5138, 3041), (12570, 2785), (10, 15349), (4103, 8368), (4106, 8368), (4134, 12249), (4166, 8368), (4362, 8368), (5122, 8368)]
private def lf_4 : List (Nat × Nat) := [(6146, 8368), (12295, 176), (7, 12464), (6, 16377), (10, 12464), (8215, 4256), (38, 12249), (70, 12464), (266, 12464), (518, 15865), (1026, 12464), (2050, 12464), (8199, 4272), (4119, 8352), (4118, 12265), (4122, 8352), (4182, 8352), (4378, 8352), (4630, 11753), (5138, 8352), (6162, 8352), (4146, 3212), (12338, 3212), (7, 4224), (10, 4224), (54, 4224), (38, 16345), (70, 4224), (266, 4224), (1026, 4224), (2050, 4224), (8199, 4224)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 46 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 46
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

private def g_s1 : Graph := extend g_0 7 1

private def g_s2 : Graph := extend g_s1 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_s2 9 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 11 (extend g_s2 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 31 (extend g_s2 9 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 11 _ sub' cert_2
  · exact sound deg 5 31 _ sub' cert_3
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)
  · exact good_sound (a := 13139) (b := 3244) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 40 (extend g_s1 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 41 (extend g_s1 5 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 42 (extend g_s1 5 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12311) (b := 3240) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_4
  · exact absurd rfl hne
  · exact good_sound (a := 12311) (b := 4072) sub' (by decide)
  · exact good_sound (a := 12311) (b := 160) sub' (by decide)
  · exact good_sound (a := 12311) (b := 4008) sub' (by decide)
  · exact good_sound (a := 12311) (b := 3752) sub' (by decide)
  · exact good_sound (a := 12311) (b := 3232) sub' (by decide)
  · exact good_sound (a := 12311) (b := 2208) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_5
  · exact sound deg 3 42 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 44 (extend g_0 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_0 7 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4150) (b := 4041) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 44 _ sub' cert_7
  · exact good_sound (a := 4150) (b := 3208) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4150) (b := 4040) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4150) (b := 3976) sub' (by decide)
  · exact good_sound (a := 4150) (b := 3720) sub' (by decide)
  · exact good_sound (a := 4150) (b := 3200) sub' (by decide)
  · exact good_sound (a := 4150) (b := 2176) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_8
  · exact good_sound (a := 4150) (b := 12233) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30310

theorem PEqualNP.Outside.L_lib_30310 : let N : List (List ℕ) := [[2, 6], [7, 12], [1, 3], [1, 10], [5, 13], [0, 2], [2, 8], [4, 5], [3, 9], [2, 3], [1, 11], [1, 7], [4, 7], [0, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30310.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
