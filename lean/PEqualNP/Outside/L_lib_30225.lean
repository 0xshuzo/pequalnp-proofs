import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30225

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [6, 13], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 26, 22, 0, 0, 0, 27, 23, 24, 28, 26, 29, 30, 31]), (5, [0, 2, 32, 33, 34, 0, 0, 35, 36, 37, 38, 39, 40, 41]), (6, [0, 0, 42, 3, 43, 44, 0, 45, 46, 47, 12, 48, 49, 50]), (10, [51, 52, 0, 0, 53, 4, 54, 55, 56, 57, 0, 58, 59, 60]), (13, [61, 62, 62, 5, 62, 0, 0, 63, 64, 65, 66, 62, 62, 0]), (1, [67, 0, 0, 6, 68, 9, 69, 70, 71, 72, 0, 73, 74, 75]), (2, [76, 77, 0, 0, 0, 78, 79, 80, 81, 82, 83, 7, 8, 84]), (4, [85, 86, 86, 87, 0, 0, 88, 89, 90, 91, 92, 0, 93, 94]), (11, [95, 96, 96, 97, 96, 0, 98, 99, 100, 101, 102, 0, 0, 103]), (2, [76, 77, 0, 0, 0, 104, 105, 80, 81, 82, 83, 10, 11, 106]), (4, [85, 86, 86, 107, 0, 0, 108, 89, 90, 91, 92, 0, 109, 110]), (11, [95, 96, 96, 111, 96, 0, 112, 99, 100, 101, 102, 0, 0, 113]), (1, [114, 0, 0, 115, 68, 13, 69, 116, 117, 118, 0, 73, 74, 75]), (13, [119, 120, 120, 14, 120, 0, 0, 121, 122, 123, 18, 120, 120, 0]), (2, [124, 125, 0, 0, 0, 104, 105, 126, 127, 128, 15, 16, 17, 106]), (9, [129, 0, 0, 130, 130, 129, 129, 129, 129, 0, 131, 130, 130, 130]), (4, [132, 133, 133, 107, 0, 0, 108, 134, 135, 136, 107, 0, 109, 110]), (11, [137, 138, 138, 111, 138, 0, 112, 139, 140, 141, 111, 0, 0, 113]), (2, [124, 125, 0, 0, 0, 104, 105, 126, 127, 128, 19, 20, 21, 106]), (9, [129, 0, 0, 130, 142, 129, 129, 129, 129, 0, 131, 143, 144, 145]), (4, [132, 133, 133, 107, 0, 0, 108, 134, 135, 136, 107, 0, 109, 110]), (11, [137, 138, 138, 111, 138, 0, 112, 139, 140, 141, 111, 0, 0, 113]), (9, [146, 0, 0, 147, 148, 146, 146, 146, 146, 0, 131, 149, 150, 151]), (0, [0, 0, 152, 153, 154, 155, 155, 0, 156, 157, 158, 159, 160, 161]), (7, [162, 0, 163, 164, 165, 162, 162, 0, 0, 25, 166, 167, 168, 169]), (9, [170, 0, 0, 147, 171, 170, 170, 170, 172, 0, 131, 173, 174, 175])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1034, 15349), (1098, 15285), (1546, 14837), (7242, 949), (5194, 2997), (9290, 2997), (1035, 14388), (6230, 40), (15, 14384), (1035, 15284), (1035, 15156), (1035, 14900), (6230, 1064), (15, 14368), (15, 12320), (15, 8224), (1035, 14452), (15, 14448), (15, 96), (1035, 15348), (1035, 15220), (1035, 14964), (15, 14432), (15, 12384), (15, 8288), (1027, 14456), (1026, 15357), (7250, 941), (1090, 15293), (1154, 14456), (1794, 14456), (1538, 14845)]
private def lf_1 : List (Nat × Nat) := [(7234, 957), (5186, 3005), (9282, 3005), (14359, 104), (14358, 104), (14486, 104), (14614, 104), (14870, 104), (15382, 104), (3, 14456), (6226, 941), (66, 15293), (130, 14456), (770, 14456), (514, 14845), (6210, 957), (4162, 3005), (8258, 3005), (7, 14456), (6, 14456), (6234, 933), (14362, 997), (134, 14456), (262, 14456), (518, 14456), (1030, 14456), (6234, 9125), (23, 104), (22, 104), (26, 15333), (90, 15269), (150, 104)]
private def lf_2 : List (Nat × Nat) := [(278, 104), (534, 104), (1046, 104), (4186, 2981), (8218, 7141), (2071, 104), (2070, 104), (2074, 13285), (2138, 13221), (2198, 104), (2326, 104), (2582, 104), (3094, 104), (10266, 5093), (7258, 933), (15386, 997), (7258, 9125), (1050, 15333), (1114, 15269), (5210, 2981), (9242, 7141), (3098, 13285), (3162, 13221), (11290, 5093), (3, 15484), (11, 15476), (130, 15484), (770, 15484), (514, 15869), (14359, 1128), (14358, 1128), (14486, 1128)]
private def lf_3 : List (Nat × Nat) := [(14614, 1128), (14870, 1128), (7, 15480), (6, 15480), (134, 15480), (262, 15480), (518, 15480), (1030, 993), (1030, 15353), (6230, 1961), (23, 1128), (22, 1128), (150, 1128), (278, 1128), (534, 1128), (2071, 1128), (2070, 1128), (2198, 1128), (2326, 1128), (2582, 1128), (1030, 15345), (1030, 15329), (1030, 13281), (1030, 9185), (14, 993), (6230, 937), (14, 15345), (14, 15329), (14, 13281), (14, 9185), (1162, 14453), (6230, 41)]
private def lf_4 : List (Nat × Nat) := [(142, 14449), (142, 97), (1162, 15221), (1162, 14965), (6230, 1065), (142, 14433), (142, 12385), (142, 8289), (270, 225), (1802, 14581), (6230, 169), (270, 14577), (6230, 1193), (270, 14561), (270, 12513), (270, 8417), (270, 737), (270, 15089), (6238, 929), (270, 15073), (270, 13025), (270, 8929)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 26 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 26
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

private def g_s1 : Graph := extend g_0 3 0

private def g_s2 : Graph := extend g_s1 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 12 (extend g_s2 6 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1035) (b := 14452) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 15) (b := 14448) sub' (by decide)
  · exact good_sound (a := 15) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1035) (b := 15348) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15220) sub' (by decide)
  · exact good_sound (a := 1035) (b := 14964) sub' (by decide)
  · exact sound deg 5 12 _ sub' cert_1
  · exact good_sound (a := 15) (b := 14432) sub' (by decide)
  · exact good_sound (a := 15) (b := 12384) sub' (by decide)
  · exact good_sound (a := 15) (b := 8288) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 1035) (b := 14388) sub' (by decide)
  · exact good_sound (a := 6230) (b := 40) sub' (by decide)
  · exact good_sound (a := 15) (b := 14384) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1035) (b := 15284) sub' (by decide)
  · exact good_sound (a := 1035) (b := 15156) sub' (by decide)
  · exact good_sound (a := 1035) (b := 14900) sub' (by decide)
  · exact good_sound (a := 6230) (b := 1064) sub' (by decide)
  · exact good_sound (a := 15) (b := 14368) sub' (by decide)
  · exact good_sound (a := 15) (b := 12320) sub' (by decide)
  · exact good_sound (a := 15) (b := 8224) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 22 (extend g_0 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 23 (extend g_0 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 24 (extend g_0 3 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 1034) (b := 15349) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1098) (b := 15285) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_3
  · exact sound deg 3 24 _ sub' cert_4
  · exact good_sound (a := 1546) (b := 14837) sub' (by decide)
  · exact good_sound (a := 1034) (b := 15349) sub' (by decide)
  · exact good_sound (a := 7242) (b := 949) sub' (by decide)
  · exact good_sound (a := 5194) (b := 2997) sub' (by decide)
  · exact good_sound (a := 9290) (b := 2997) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30225

theorem PEqualNP.Outside.L_lib_30225 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [6, 13], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30225.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
