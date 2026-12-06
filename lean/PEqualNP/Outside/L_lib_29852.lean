import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29852

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 3 ∧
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
  a.testBit 1 && b.testBit 3 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [41, 0, 0, 41, 1, 41, 16, 41, 41, 0, 42, 25, 41]), (10, [2, 43, 0, 0, 44, 5, 45, 46, 47, 48, 0, 49, 8]), (5, [0, 3, 50, 51, 52, 0, 0, 53, 54, 55, 56, 57, 51]), (6, [0, 0, 58, 59, 59, 59, 0, 60, 61, 62, 4, 63, 59]), (11, [64, 65, 65, 0, 0, 66, 67, 68, 69, 70, 71, 0, 72]), (4, [73, 6, 74, 75, 0, 0, 0, 76, 77, 78, 7, 79, 75]), (6, [0, 0, 80, 81, 82, 81, 0, 83, 84, 85, 86, 87, 81]), (11, [88, 65, 65, 0, 0, 89, 90, 68, 69, 91, 71, 0, 92]), (3, [93, 9, 94, 0, 0, 95, 15, 96, 97, 98, 99, 100, 0]), (4, [101, 10, 102, 103, 0, 0, 0, 104, 105, 106, 11, 107, 12]), (6, [0, 0, 108, 81, 109, 81, 0, 110, 111, 112, 86, 113, 81]), (11, [88, 65, 65, 0, 0, 89, 90, 68, 69, 91, 71, 0, 92]), (11, [114, 115, 115, 0, 0, 116, 67, 117, 118, 119, 71, 0, 13]), (5, [0, 120, 120, 51, 14, 0, 0, 121, 122, 123, 56, 120, 51]), (12, [124, 125, 125, 126, 0, 0, 127, 128, 129, 130, 131, 125, 0]), (4, [101, 132, 102, 103, 0, 0, 0, 133, 134, 135, 132, 136, 132]), (10, [17, 43, 0, 0, 44, 19, 45, 46, 47, 48, 0, 49, 20]), (4, [18, 137, 137, 138, 0, 0, 0, 139, 140, 141, 142, 137, 138]), (6, [0, 0, 58, 143, 59, 143, 0, 144, 145, 146, 147, 63, 143]), (4, [73, 137, 137, 75, 0, 0, 0, 139, 140, 78, 142, 137, 75]), (4, [101, 137, 137, 103, 0, 0, 0, 139, 140, 106, 142, 137, 21]), (3, [148, 22, 149, 0, 0, 150, 148, 148, 148, 148, 99, 151, 0]), (11, [114, 115, 115, 0, 0, 116, 152, 117, 118, 119, 71, 0, 23]), (5, [0, 120, 120, 51, 24, 0, 0, 121, 122, 123, 56, 120, 51]), (12, [153, 125, 125, 126, 0, 0, 153, 153, 153, 153, 131, 125, 0]), (10, [26, 43, 0, 0, 44, 29, 45, 46, 47, 48, 0, 49, 32]), (5, [0, 27, 50, 51, 52, 0, 0, 53, 54, 55, 56, 57, 51]), (6, [0, 0, 58, 59, 59, 59, 0, 60, 61, 62, 28, 63, 59]), (2, [154, 155, 0, 0, 156, 157, 158, 159, 160, 161, 162, 0, 163]), (4, [73, 30, 74, 75, 0, 0, 0, 76, 77, 78, 31, 79, 75]), (6, [0, 0, 80, 81, 82, 81, 0, 83, 84, 85, 86, 87, 81]), (2, [164, 155, 0, 0, 156, 165, 166, 159, 160, 167, 162, 0, 168])]
private def br_1 : List (Nat × List Nat) := [(3, [93, 33, 94, 0, 0, 95, 40, 96, 97, 98, 99, 100, 0]), (4, [101, 34, 102, 103, 0, 0, 0, 104, 105, 106, 35, 107, 36]), (6, [0, 0, 108, 81, 109, 81, 0, 110, 111, 112, 86, 113, 81]), (2, [164, 155, 0, 0, 156, 165, 166, 159, 160, 167, 162, 0, 168]), (2, [169, 170, 0, 0, 156, 171, 158, 172, 173, 174, 162, 0, 37]), (11, [114, 175, 175, 0, 0, 116, 152, 176, 177, 119, 178, 0, 38]), (5, [0, 179, 179, 51, 39, 0, 0, 180, 181, 123, 56, 182, 51]), (12, [124, 183, 183, 126, 0, 0, 184, 185, 186, 130, 131, 187, 0]), (4, [101, 132, 102, 103, 0, 0, 0, 133, 134, 135, 132, 136, 132])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(2134, 5033), (2134, 6057), (1026, 7165), (1106, 7085), (1090, 7101), (1154, 7037), (1282, 6909), (1538, 6653), (3154, 5037), (1155, 6204), (2134, 4136), (1155, 4152), (1283, 6844), (1155, 6972), (1155, 6716), (2134, 5160), (1155, 6200), (1155, 6268), (1155, 4216), (1283, 6908), (1155, 7036), (1155, 6780), (1155, 6264), (2183, 5240), (2054, 6137), (2086, 6105), (2118, 5049), (2182, 6009), (2310, 5881), (2566, 5240), (3078, 5113), (6182, 2009)]
private def lf_1 : List (Nat × Nat) := [(1122, 7069), (1122, 6172), (1122, 4120), (1122, 7068), (1122, 6940), (1122, 6684), (1122, 6168), (1187, 6236), (2070, 4200), (1187, 4184), (1315, 6876), (1187, 7004), (1187, 6748), (2070, 5224), (1187, 6232), (2183, 5144), (2150, 5144), (2118, 6073), (2566, 5144), (6246, 1048), (5202, 2957), (5202, 2060), (5202, 2989), (5202, 2956), (5202, 2828), (5202, 2572), (2134, 1032), (5202, 2056), (5218, 2973), (5218, 2076), (5218, 24), (5218, 2972)]
private def lf_2 : List (Nat × Nat) := [(5218, 2844), (5218, 2588), (5218, 2072), (5283, 2140), (5283, 88), (5411, 2780), (5283, 2908), (5283, 2652), (5283, 2136), (2183, 4120), (2054, 5113), (2150, 4120), (2182, 4985), (2310, 4857), (2566, 4120), (6182, 985), (6310, 857), (6438, 729), (5666, 2525), (6279, 56), (6150, 1017), (2102, 4104), (6214, 953), (6278, 889), (6406, 761), (6662, 56), (2102, 5128), (5138, 3021), (5266, 2893), (5394, 2765), (5650, 2509), (7186, 973)]
private def lf_3 : List (Nat × Nat) := [(2070, 5097), (1155, 4120), (2198, 4969), (2326, 4841), (1155, 6684), (3094, 5097), (2199, 4200), (2327, 4840), (2199, 4968), (2199, 4712), (2199, 5224), (6166, 969), (5138, 2060), (6166, 1001), (5138, 2056), (2118, 4120), (2102, 5065), (135, 5240), (6, 8185), (86, 7081), (38, 8153), (70, 7097), (134, 8057), (262, 7929), (518, 5240), (1030, 7161), (4134, 4057), (135, 5144), (102, 5144), (70, 8121), (518, 5144), (4198, 1048)]
private def lf_4 : List (Nat × Nat) := [(135, 4120), (6, 7161), (102, 4120), (134, 7033), (262, 6905), (518, 4120), (2054, 4120), (2182, 4120), (2310, 4120), (3078, 4120), (4134, 3033), (4262, 2905), (4390, 2777), (7202, 989), (4102, 3065), (6214, 56), (6278, 56), (6406, 56), (6150, 56)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 41 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 41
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 2 (extend g_s1 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_s1 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 8 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 2 _ sub' cert_0
  · exact good_sound (a := 1026) (b := 7165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 7085) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 1090) (b := 7101) sub' (by decide)
  · exact good_sound (a := 1154) (b := 7037) sub' (by decide)
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact good_sound (a := 1538) (b := 6653) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3154) (b := 5037) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_2

private def g_s2 : Graph := extend g_0 9 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 17 (extend g_s2 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 19 (extend g_s2 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 20 (extend g_s2 10 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 17 _ sub' cert_3
  · exact good_sound (a := 1026) (b := 7165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 7085) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_4
  · exact good_sound (a := 1090) (b := 7101) sub' (by decide)
  · exact good_sound (a := 1154) (b := 7037) sub' (by decide)
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact good_sound (a := 1538) (b := 6653) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3154) (b := 5037) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_5

private def g_s3 : Graph := extend g_0 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 26 (extend g_s3 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 29 (extend g_s3 10 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 33 (extend g_s4 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 40 (extend g_s4 3 6) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5202) (b := 2957) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_8
  · exact good_sound (a := 5202) (b := 2060) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5202) (b := 2989) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_9
  · exact good_sound (a := 5202) (b := 2956) sub' (by decide)
  · exact good_sound (a := 5202) (b := 2828) sub' (by decide)
  · exact good_sound (a := 5202) (b := 2572) sub' (by decide)
  · exact good_sound (a := 2134) (b := 1032) sub' (by decide)
  · exact good_sound (a := 5202) (b := 2056) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 26 _ sub' cert_6
  · exact good_sound (a := 1026) (b := 7165) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 7085) sub' (by decide)
  · exact sound deg 3 29 _ sub' cert_7
  · exact good_sound (a := 1090) (b := 7101) sub' (by decide)
  · exact good_sound (a := 1154) (b := 7037) sub' (by decide)
  · exact good_sound (a := 1282) (b := 6909) sub' (by decide)
  · exact good_sound (a := 1538) (b := 6653) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3154) (b := 5037) sub' (by decide)
  · exact node_4 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2134) (b := 6057) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2134) (b := 5033) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29852

theorem PEqualNP.Outside.L_lib_29852 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29852.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
