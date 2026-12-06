import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30367

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 4 ∧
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
  a.testBit 2 && b.testBit 4 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 4 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [20, 1, 0, 0, 0, 21, 2, 22, 23, 24, 4, 25, 26, 5]), (9, [27, 0, 0, 28, 27, 27, 27, 27, 27, 0, 29, 30, 27, 27]), (12, [0, 31, 3, 32, 33, 33, 0, 34, 35, 36, 37, 38, 0, 39]), (9, [40, 0, 0, 41, 40, 42, 40, 40, 40, 0, 43, 44, 42, 40]), (1, [45, 0, 0, 46, 45, 45, 45, 45, 45, 45, 0, 47, 45, 45]), (6, [0, 48, 6, 49, 50, 51, 0, 52, 53, 54, 55, 56, 51, 0]), (9, [57, 0, 0, 58, 57, 57, 57, 57, 57, 0, 59, 60, 57, 7]), (4, [61, 62, 8, 63, 0, 0, 0, 61, 61, 61, 64, 65, 66, 61]), (12, [0, 67, 40, 40, 68, 40, 0, 69, 70, 71, 72, 40, 0, 9]), (5, [10, 73, 74, 74, 75, 0, 0, 76, 77, 78, 79, 74, 0, 15]), (13, [0, 0, 80, 11, 81, 82, 81, 83, 84, 85, 14, 86, 87, 0]), (10, [88, 89, 0, 0, 89, 12, 89, 90, 91, 92, 0, 13, 93, 89]), (11, [94, 95, 96, 96, 0, 0, 97, 98, 99, 100, 101, 0, 102, 103]), (3, [104, 105, 106, 0, 0, 107, 108, 109, 110, 111, 112, 0, 113, 114]), (1, [115, 0, 0, 116, 117, 118, 117, 119, 120, 121, 0, 122, 123, 117]), (13, [0, 0, 80, 16, 124, 125, 124, 126, 127, 128, 19, 129, 130, 0]), (10, [131, 131, 0, 0, 131, 17, 131, 131, 131, 131, 0, 18, 132, 133]), (11, [94, 95, 96, 96, 0, 0, 97, 98, 99, 100, 101, 0, 102, 103]), (3, [104, 105, 106, 0, 0, 134, 108, 109, 110, 111, 112, 0, 113, 114]), (1, [115, 0, 0, 116, 135, 118, 135, 136, 137, 138, 0, 122, 139, 135])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(133, 15482), (4261, 11354), (132, 16251), (260, 16123), (516, 15867), (6309, 9306), (4229, 11386), (6, 13297), (6, 15353), (6, 16377), (6, 15345), (197, 7226), (197, 6200), (197, 4144), (325, 7866), (197, 7994), (197, 7738), (197, 7224), (197, 6192), (197, 15418), (6188, 9169), (8262, 7097), (8262, 5041), (8262, 8121), (8262, 7089), (1028, 13299), (1028, 15355), (1028, 15347), (8325, 7290), (8198, 6264), (6317, 80), (8198, 4208)]
private def lf_1 : List (Nat × Nat) := [(8453, 7930), (8325, 8058), (8325, 7802), (8198, 7288), (8198, 6256), (8198, 5105), (8198, 7161), (8198, 8185), (8198, 7153), (2156, 9105), (8325, 3098), (8198, 2072), (8198, 3096), (8198, 2064), (2156, 13201), (6190, 9169), (8198, 4144), (6316, 9041), (6444, 8913), (8325, 7738), (7212, 9169), (2094, 9169), (2092, 9169), (8198, 48), (2220, 9041), (2348, 8913), (8325, 3642), (3116, 9169), (8196, 8187), (2221, 8272), (12324, 4059), (2349, 8912)]
private def lf_2 : List (Nat × Nat) := [(2221, 9040), (2221, 8784), (14372, 2011), (2221, 12368), (14380, 2003), (2221, 9298), (2349, 9938), (2221, 10066), (2221, 9810), (2221, 13394), (2189, 13426), (2062, 13297), (2060, 14323), (2124, 14259), (2188, 14195), (2316, 14067), (2572, 13811), (3084, 13297), (6220, 10163), (10252, 6131), (141, 15474), (14, 13297), (12, 16371), (173, 11346), (76, 16307), (140, 16243), (268, 16115), (524, 15859), (1036, 13297), (4172, 12211), (8204, 8179), (15404, 979)]
private def lf_3 : List (Nat × Nat) := [(9220, 7163), (2221, 8274), (9220, 5107), (2349, 8914), (2221, 9042), (2221, 8786), (9220, 7155), (2221, 12370), (6317, 8272), (8228, 4059), (6445, 8912), (6317, 9040), (6317, 8784), (10276, 2011), (12292, 4091), (10284, 2003), (10284, 6099), (6317, 9298), (8236, 4051), (6317, 8274), (6445, 8914), (6317, 9042), (6317, 8786), (11308, 5075)]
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
private theorem cert_0 : check 2 1 (extend g_0 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 2 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 4 (extend g_0 2 10) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 2 13

private def g_s2 : Graph := extend g_s1 6 2

private def g_s3 : Graph := extend g_s2 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 8 (extend g_s3 4 2) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2156) (b := 9105) sub' (by decide)
  · exact good_sound (a := 8325) (b := 3098) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_3
  · exact good_sound (a := 8198) (b := 2072) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2156) (b := 9105) sub' (by decide)
  · exact good_sound (a := 2156) (b := 9105) sub' (by decide)
  · exact good_sound (a := 2156) (b := 9105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 3096) sub' (by decide)
  · exact good_sound (a := 8198) (b := 2064) sub' (by decide)
  · exact good_sound (a := 2156) (b := 13201) sub' (by decide)
  · exact good_sound (a := 2156) (b := 9105) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 8198) (b := 7161) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8198) (b := 8185) sub' (by decide)
  · exact good_sound (a := 8198) (b := 7153) sub' (by decide)
  · exact good_sound (a := 8198) (b := 5105) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 8325) (b := 7290) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 8198) (b := 6264) sub' (by decide)
  · exact good_sound (a := 6317) (b := 80) sub' (by decide)
  · exact good_sound (a := 8198) (b := 4208) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8453) (b := 7930) sub' (by decide)
  · exact good_sound (a := 8325) (b := 8058) sub' (by decide)
  · exact good_sound (a := 8325) (b := 7802) sub' (by decide)
  · exact good_sound (a := 8198) (b := 7288) sub' (by decide)
  · exact good_sound (a := 8198) (b := 6256) sub' (by decide)
  · exact good_sound (a := 8198) (b := 4208) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 15482) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4261) (b := 11354) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_1
  · exact good_sound (a := 132) (b := 16251) sub' (by decide)
  · exact good_sound (a := 260) (b := 16123) sub' (by decide)
  · exact good_sound (a := 516) (b := 15867) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_2
  · exact good_sound (a := 6309) (b := 9306) sub' (by decide)
  · exact good_sound (a := 4229) (b := 11386) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30367

theorem PEqualNP.Outside.L_lib_30367 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 4], [4, 11], [5, 6], [6, 12], [0, 13], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30367.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
