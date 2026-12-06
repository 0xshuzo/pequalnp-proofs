import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30227

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 2, 20, 6, 21, 22, 23, 24, 0, 25, 26, 8]), (6, [0, 0, 27, 27, 27, 27, 0, 28, 29, 30, 27, 27, 27, 27]), (12, [31, 3, 32, 4, 32, 0, 0, 33, 34, 35, 32, 32, 0, 36]), (6, [0, 0, 37, 38, 37, 38, 0, 39, 40, 41, 38, 37, 37, 38]), (11, [42, 43, 43, 0, 0, 44, 45, 46, 47, 48, 49, 0, 5, 50]), (4, [51, 52, 53, 54, 0, 0, 55, 56, 57, 58, 54, 53, 0, 59]), (12, [60, 7, 61, 61, 61, 0, 0, 62, 63, 64, 61, 61, 0, 65]), (6, [0, 0, 66, 38, 66, 38, 0, 67, 68, 69, 38, 66, 66, 38]), (5, [70, 9, 71, 72, 71, 0, 0, 73, 74, 75, 72, 71, 71, 0]), (6, [0, 0, 76, 76, 76, 76, 0, 77, 78, 79, 76, 76, 76, 10]), (3, [80, 11, 81, 0, 0, 0, 82, 83, 84, 85, 86, 81, 87, 82]), (12, [88, 38, 38, 89, 38, 0, 0, 90, 91, 92, 89, 38, 0, 12]), (13, [0, 93, 13, 94, 95, 94, 0, 96, 97, 98, 94, 99, 100, 0]), (4, [101, 102, 102, 103, 0, 0, 14, 104, 105, 106, 103, 102, 0, 17]), (9, [107, 0, 0, 107, 15, 107, 108, 107, 107, 0, 107, 16, 109, 107]), (11, [110, 111, 111, 0, 0, 112, 113, 114, 115, 116, 117, 0, 118, 119]), (2, [120, 121, 0, 0, 122, 123, 124, 125, 126, 127, 128, 0, 129, 130]), (9, [131, 0, 0, 131, 18, 131, 131, 131, 131, 0, 131, 19, 132, 133]), (11, [110, 111, 111, 0, 0, 112, 113, 114, 115, 116, 117, 0, 118, 119]), (2, [120, 121, 0, 0, 134, 123, 124, 125, 126, 127, 128, 0, 129, 130])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(4178, 12205), (66, 16317), (130, 16253), (258, 16125), (514, 15869), (6226, 10157), (4162, 12221), (131, 15484), (259, 16124), (131, 16252), (131, 15996), (106, 8085), (106, 7188), (106, 8084), (106, 7956), (106, 7700), (106, 16277), (8363, 7252), (6166, 9320), (8491, 7892), (8363, 8020), (8363, 7764), (2183, 5144), (2054, 5144), (2150, 5144), (2118, 5144), (2182, 5144), (2310, 5144), (2566, 5144), (4122, 3076), (10310, 5144), (106, 3989)]
private def lf_1 : List (Nat × Nat) := [(26, 16357), (106, 3092), (6214, 1048), (90, 16293), (154, 16229), (282, 16101), (538, 15845), (106, 12181), (98, 8093), (98, 7196), (98, 8092), (98, 7964), (98, 7708), (98, 16285), (8355, 7260), (8483, 7900), (8355, 8028), (8355, 7772), (8258, 8125), (8258, 7228), (6230, 1064), (8258, 8124), (8258, 7996), (8258, 7740), (8323, 7292), (8451, 7932), (8323, 8060), (8323, 7804), (8258, 3981), (8258, 3084), (2102, 9288), (8258, 3980)]
private def lf_2 : List (Nat × Nat) := [(8258, 3852), (8258, 3596), (2102, 1032), (2102, 13384), (6295, 9320), (8258, 7196), (6294, 9320), (6422, 9320), (6678, 9320), (8194, 8189), (6230, 9256), (12306, 4077), (8322, 8061), (8450, 7933), (8706, 7677), (14354, 2029), (12290, 4093), (2199, 9320), (2070, 9320), (8258, 3100), (2198, 9320), (2326, 9320), (2582, 9320), (2134, 10153), (14358, 2025), (2134, 14249), (2183, 13432), (2054, 14329), (2086, 14297), (2118, 14265), (2182, 14201), (2310, 14073)]
private def lf_3 : List (Nat × Nat) := [(2566, 13432), (8258, 3076), (6182, 10201), (10246, 6137), (135, 13432), (6, 16377), (86, 12201), (38, 16345), (70, 16313), (134, 16249), (262, 16121), (518, 13432), (8258, 1028), (4134, 12249), (8198, 8185), (10262, 2025), (10262, 6121), (6230, 10153), (8214, 4073)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 20 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 20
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 2 (extend g_0 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 6 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 13

private def g_s2 : Graph := extend g_s1 5 1

private def g_s3 : Graph := extend g_s2 6 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 11 (extend g_s3 3 1) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8258) (b := 3981) sub' (by decide)
  · exact sound deg 6 11 _ sub' cert_3
  · exact good_sound (a := 8258) (b := 3084) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9288) sub' (by decide)
  · exact good_sound (a := 8258) (b := 3980) sub' (by decide)
  · exact good_sound (a := 8258) (b := 3852) sub' (by decide)
  · exact good_sound (a := 8258) (b := 3596) sub' (by decide)
  · exact good_sound (a := 2102) (b := 1032) sub' (by decide)
  · exact good_sound (a := 8258) (b := 3084) sub' (by decide)
  · exact good_sound (a := 2102) (b := 13384) sub' (by decide)
  · exact good_sound (a := 2102) (b := 9288) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8451) (b := 7932) sub' (by decide)
  · exact good_sound (a := 8323) (b := 8060) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7804) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact good_sound (a := 8323) (b := 7292) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8258) (b := 8125) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8258) (b := 7228) sub' (by decide)
  · exact good_sound (a := 6230) (b := 1064) sub' (by decide)
  · exact good_sound (a := 8258) (b := 7228) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8258) (b := 8124) sub' (by decide)
  · exact good_sound (a := 8258) (b := 7996) sub' (by decide)
  · exact good_sound (a := 8258) (b := 7740) sub' (by decide)
  · exact good_sound (a := 6230) (b := 1064) sub' (by decide)
  · exact good_sound (a := 8258) (b := 7228) sub' (by decide)
  · exact good_sound (a := 8258) (b := 7228) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 2 _ sub' cert_1
  · exact good_sound (a := 4178) (b := 12205) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_2
  · exact good_sound (a := 66) (b := 16317) sub' (by decide)
  · exact good_sound (a := 130) (b := 16253) sub' (by decide)
  · exact good_sound (a := 258) (b := 16125) sub' (by decide)
  · exact good_sound (a := 514) (b := 15869) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6226) (b := 10157) sub' (by decide)
  · exact good_sound (a := 4162) (b := 12221) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30227

theorem PEqualNP.Outside.L_lib_30227 : let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30227.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
