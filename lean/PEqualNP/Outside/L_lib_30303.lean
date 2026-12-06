import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30303

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [12, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 9 ∧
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
  a.testBit 1 && b.testBit 9 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 5, 9, 34, 0, 0, 21, 25, 26, 34, 27, 0, 30, 32]), (1, [2, 0, 0, 3, 35, 36, 37, 38, 39, 0, 40, 4, 41, 42]), (6, [0, 0, 43, 43, 43, 43, 0, 44, 45, 43, 43, 43, 43, 43]), (13, [0, 46, 47, 48, 47, 48, 0, 49, 50, 48, 47, 48, 48, 0]), (13, [0, 51, 52, 48, 52, 48, 0, 53, 54, 48, 52, 48, 48, 0]), (1, [6, 0, 0, 55, 35, 7, 37, 38, 39, 0, 40, 56, 41, 42]), (6, [0, 0, 43, 43, 43, 43, 0, 44, 45, 43, 43, 43, 43, 43]), (4, [57, 8, 58, 58, 0, 0, 0, 59, 60, 58, 58, 58, 61, 62]), (6, [0, 0, 63, 64, 63, 64, 0, 65, 66, 64, 63, 64, 64, 64]), (1, [67, 0, 0, 10, 35, 68, 37, 38, 39, 0, 40, 13, 41, 42]), (10, [69, 11, 70, 0, 0, 71, 12, 72, 73, 70, 0, 74, 75, 76]), (6, [0, 0, 77, 78, 78, 78, 0, 79, 80, 78, 77, 78, 78, 78]), (4, [81, 82, 83, 84, 0, 0, 0, 85, 86, 84, 83, 84, 87, 88]), (3, [89, 14, 90, 0, 0, 91, 20, 92, 93, 94, 90, 0, 95, 96]), (4, [97, 15, 98, 98, 0, 0, 0, 99, 100, 98, 98, 16, 101, 102]), (6, [0, 0, 103, 64, 103, 64, 0, 104, 105, 64, 103, 64, 64, 64]), (10, [106, 107, 107, 0, 0, 108, 84, 109, 110, 111, 0, 17, 112, 113]), (6, [0, 0, 103, 114, 114, 114, 0, 104, 105, 114, 103, 18, 114, 114]), (8, [115, 0, 0, 115, 115, 115, 115, 115, 0, 115, 19, 116, 115, 115]), (2, [117, 118, 0, 0, 119, 120, 121, 122, 123, 124, 0, 125, 126, 127]), (4, [97, 128, 98, 98, 0, 0, 0, 129, 130, 98, 131, 128, 101, 102]), (1, [22, 0, 0, 132, 35, 23, 37, 38, 39, 0, 40, 133, 41, 42]), (6, [0, 0, 43, 43, 43, 43, 0, 44, 45, 43, 43, 43, 43, 43]), (4, [57, 24, 58, 58, 0, 0, 0, 59, 60, 58, 58, 58, 61, 62]), (6, [0, 0, 63, 64, 63, 64, 0, 65, 66, 64, 63, 64, 64, 64]), (1, [134, 0, 0, 135, 35, 136, 37, 38, 39, 0, 40, 137, 41, 42]), (1, [138, 0, 0, 139, 35, 140, 37, 38, 39, 0, 40, 141, 41, 42]), (1, [67, 0, 0, 28, 35, 68, 37, 38, 39, 0, 40, 29, 41, 42]), (2, [142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 0, 150, 151, 152]), (10, [153, 154, 155, 0, 0, 156, 157, 158, 159, 155, 0, 154, 160, 161]), (1, [31, 0, 0, 162, 35, 163, 37, 38, 39, 0, 40, 164, 41, 42]), (6, [0, 0, 43, 43, 43, 43, 0, 44, 45, 43, 43, 43, 43, 43])]
private def br_1 : List (Nat × List Nat) := [(1, [33, 0, 0, 165, 35, 166, 37, 38, 39, 0, 40, 167, 41, 42]), (6, [0, 0, 43, 43, 43, 43, 0, 44, 45, 43, 43, 43, 43, 43])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(1110, 2568), (82, 16301), (4194, 3981), (66, 16317), (130, 16253), (258, 16125), (1106, 15277), (4162, 12221), (8258, 8125), (131, 15996), (259, 16124), (131, 16252), (10282, 2005), (2187, 13876), (1110, 14888), (2315, 14004), (2187, 14132), (10274, 2013), (2179, 13884), (2307, 14012), (2179, 14140), (2058, 14325), (2050, 14333), (4194, 3997), (4194, 3612), (4194, 3996), (4194, 3868), (8290, 8093), (4194, 12189), (4259, 3676), (1046, 14952), (4387, 3804)]
private def lf_1 : List (Nat × Nat) := [(4259, 3932), (131, 3596), (4194, 3596), (90, 1925), (90, 1540), (90, 14245), (90, 1924), (90, 1796), (90, 16293), (90, 14213), (90, 10117), (6315, 1620), (1030, 14968), (6443, 1748), (6315, 1876), (6250, 1941), (26, 1989), (6250, 1556), (1094, 2584), (154, 1861), (282, 1733), (10346, 6037), (6250, 10133), (2130, 1933), (2130, 1548), (2130, 14253), (2130, 1932), (2130, 1804), (1110, 520), (2130, 14221), (2130, 10125), (6242, 1949)]
private def lf_2 : List (Nat × Nat) := [(6242, 1564), (6242, 1948), (6242, 1820), (10338, 6045), (6242, 10141), (6307, 1628), (6435, 1756), (6307, 1884), (1159, 2584), (1030, 2584), (5222, 2584), (1158, 2584), (1286, 2584), (2066, 1540), (5190, 2584), (9286, 2584), (3078, 12920), (3078, 13305), (1110, 15273), (135, 14968), (6, 16377), (86, 16297), (4198, 2584), (70, 16313), (134, 16249), (262, 14968), (2066, 516), (2054, 14329), (4166, 12217), (8262, 8121), (2066, 1997), (2194, 1869)]
private def lf_3 : List (Nat × Nat) := [(2322, 1741), (3090, 973), (2122, 14261), (2114, 14269), (259, 3724), (2186, 14197), (4194, 3980), (2178, 14205), (131, 3852), (2314, 14069), (4194, 3852), (2306, 14077), (135, 3592), (6, 3592), (86, 3592), (4198, 3592), (70, 3592), (134, 3592), (262, 3592), (90, 516), (90, 15269), (4166, 3592), (8262, 3592), (2130, 1925), (3074, 13309), (2130, 1540), (2130, 14245), (3138, 13245), (2130, 1924), (2130, 1796), (2130, 14213), (2130, 10117)]
private def lf_4 : List (Nat × Nat) := [(6218, 10165), (8290, 8077), (6210, 10173), (10314, 6069), (4194, 12173), (10306, 6077)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 34 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 34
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
private theorem cert_0 : check 3 1 (extend g_0 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_0 11 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 10 (extend g_s1 1 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 14 (extend g_s2 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 20 (extend g_s2 3 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2130) (b := 1933) sub' (by decide)
  · exact sound deg 6 14 _ sub' cert_3
  · exact good_sound (a := 2130) (b := 1548) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2130) (b := 14253) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_4
  · exact good_sound (a := 2130) (b := 1932) sub' (by decide)
  · exact good_sound (a := 2130) (b := 1804) sub' (by decide)
  · exact good_sound (a := 1110) (b := 520) sub' (by decide)
  · exact good_sound (a := 2130) (b := 1548) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2130) (b := 14221) sub' (by decide)
  · exact good_sound (a := 2130) (b := 10125) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 3596) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 10 _ sub' cert_2
  · exact good_sound (a := 82) (b := 16301) sub' (by decide)
  · exact good_sound (a := 4194) (b := 3596) sub' (by decide)
  · exact good_sound (a := 66) (b := 16317) sub' (by decide)
  · exact good_sound (a := 130) (b := 16253) sub' (by decide)
  · exact good_sound (a := 258) (b := 16125) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1106) (b := 15277) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4162) (b := 12221) sub' (by decide)
  · exact good_sound (a := 8258) (b := 8125) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 21 (extend g_0 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 25 (extend g_0 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 26 (extend g_0 11 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 27 (extend g_0 11 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 30 (extend g_0 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 32 (extend g_0 11 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 1 _ sub' cert_0
  · exact sound deg 4 5 _ sub' cert_1
  · exact node_1 deg sub'
  · exact good_sound (a := 1110) (b := 2568) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 21 _ sub' cert_5
  · exact sound deg 2 25 _ sub' cert_6
  · exact sound deg 2 26 _ sub' cert_7
  · exact good_sound (a := 1110) (b := 2568) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_8
  · exact absurd rfl hne
  · exact sound deg 3 30 _ sub' cert_9
  · exact sound deg 3 32 _ sub' cert_10

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30303

theorem PEqualNP.Outside.L_lib_30303 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 11], [5, 6], [12, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30303.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
