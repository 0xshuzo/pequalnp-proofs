import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30373

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 8], [4, 5], [1, 2], [5, 11], [6, 12], [0, 7], [0, 1], [2, 9], [4, 10], [2, 4], [5, 6], [6, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(0, [0, 0, 1, 0, 30, 5, 31, 7, 32, 33, 34, 35, 8]), (11, [2, 36, 3, 36, 36, 0, 0, 37, 36, 36, 36, 0, 38]), (6, [0, 39, 40, 40, 39, 40, 0, 0, 39, 39, 41, 39, 40]), (10, [42, 42, 0, 43, 0, 44, 45, 46, 42, 42, 0, 4, 47]), (4, [48, 49, 50, 50, 0, 0, 51, 52, 49, 49, 49, 0, 53]), (11, [6, 54, 54, 54, 54, 0, 0, 55, 54, 54, 54, 0, 56]), (6, [0, 57, 40, 40, 57, 40, 0, 0, 57, 57, 41, 57, 40]), (6, [0, 58, 58, 58, 58, 58, 0, 0, 58, 58, 58, 58, 58]), (5, [9, 59, 60, 60, 59, 0, 0, 61, 59, 59, 62, 59, 0]), (6, [0, 63, 63, 63, 63, 63, 0, 0, 63, 63, 63, 63, 10]), (2, [11, 64, 0, 65, 0, 0, 66, 67, 64, 64, 68, 69, 66]), (11, [40, 40, 70, 70, 40, 0, 0, 71, 40, 40, 72, 0, 12]), (12, [73, 13, 74, 74, 75, 74, 0, 0, 76, 77, 78, 79, 0]), (3, [14, 0, 0, 0, 80, 81, 82, 29, 83, 84, 85, 86, 82]), (4, [87, 87, 88, 88, 0, 0, 15, 89, 87, 87, 90, 0, 22]), (10, [91, 91, 0, 92, 0, 93, 16, 94, 91, 91, 0, 95, 19]), (7, [0, 0, 96, 96, 97, 96, 98, 0, 17, 18, 99, 100, 96]), (1, [101, 0, 0, 102, 103, 104, 105, 106, 0, 107, 108, 109, 110]), (8, [111, 111, 0, 112, 113, 114, 115, 116, 0, 0, 117, 118, 119]), (7, [0, 0, 96, 96, 120, 96, 98, 0, 20, 21, 99, 100, 96]), (1, [101, 0, 0, 102, 103, 104, 105, 106, 0, 107, 121, 109, 110]), (8, [111, 111, 0, 112, 113, 114, 115, 116, 0, 0, 122, 118, 119]), (10, [91, 91, 0, 92, 0, 93, 23, 94, 91, 91, 0, 95, 26]), (7, [0, 0, 123, 123, 97, 123, 123, 0, 24, 25, 124, 125, 126]), (1, [101, 0, 0, 102, 127, 104, 105, 106, 0, 128, 108, 109, 110]), (8, [111, 111, 0, 112, 129, 114, 115, 116, 0, 0, 117, 118, 119]), (7, [0, 0, 123, 123, 120, 123, 123, 0, 27, 28, 124, 125, 126]), (1, [101, 0, 0, 102, 127, 104, 105, 106, 0, 128, 121, 109, 110]), (8, [111, 111, 0, 112, 129, 114, 115, 116, 0, 0, 122, 118, 119]), (7, [0, 0, 126, 130, 131, 132, 133, 0, 134, 135, 136, 137, 133])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2129, 6062), (65, 8126), (2897, 4270), (2641, 4526), (3153, 4526), (2113, 6078), (101, 3866), (101, 3994), (101, 8090), (4261, 3930), (2835, 4204), (2835, 5228), (1795, 2076), (2069, 1802), (1891, 2076), (1859, 2076), (1923, 2076), (5955, 2076), (21, 8170), (101, 1818), (3907, 28), (85, 8106), (101, 1946), (101, 6042), (97, 3870), (97, 3998), (97, 8094), (4257, 3934), (129, 8062), (4161, 3902), (2899, 44), (4161, 4030)]
private def lf_1 : List (Nat × Nat) := [(2899, 1068), (4225, 3966), (4161, 1806), (819, 12), (819, 4172), (4161, 1934), (819, 1036), (819, 6220), (4161, 3870), (2963, 4204), (3859, 4204), (4097, 4094), (2899, 4140), (6161, 2030), (6929, 238), (6673, 494), (2899, 5164), (6145, 2046), (7, 6264), (7, 4200), (7, 4168), (7, 8056), (7, 7800), (7, 7288), (7, 6248), (787, 4204), (4161, 1822), (915, 4204), (1811, 4204), (1795, 6268), (4161, 1802), (1827, 6236)]
private def lf_2 : List (Nat × Nat) := [(1923, 6268), (3875, 4188), (851, 4268), (1859, 6332), (6931, 236), (851, 5292), (851, 6316), (3, 8188), (4161, 10), (83, 6060), (35, 8156), (67, 8124), (131, 6268), (595, 4524), (1091, 7100), (2083, 6108), (4099, 4092), (259, 7932), (4161, 266), (339, 5804), (291, 7900), (323, 7868), (387, 6268), (1347, 6844), (2339, 5852), (4355, 3836), (5891, 2300), (5123, 3068), (5379, 2812), (4883, 236), (4883, 1260), (4883, 2284)]
private def lf_3 : List (Nat × Nat) := [(2899, 4268), (4115, 2028), (4627, 492), (4371, 1772), (7, 136), (7, 6392), (7, 4328), (7, 4296), (7, 8184), (7, 7928), (7, 7416), (7, 6376)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 30 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 30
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 4 1 (extend g_0 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 5 (extend g_0 0 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 7 (extend g_0 0 7) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 0 12

private def g_s2 : Graph := extend g_s1 5 0

private def g_s3 : Graph := extend g_s2 6 12

private def g_s4 : Graph := extend g_s3 2 0

private def g_s5 : Graph := extend g_s4 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 13 (extend g_s5 12 1) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4097) (b := 4094) sub' (by decide)
  · exact sound deg 6 13 _ sub' cert_3
  · exact good_sound (a := 2899) (b := 4140) sub' (by decide)
  · exact good_sound (a := 2899) (b := 4140) sub' (by decide)
  · exact good_sound (a := 6161) (b := 2030) sub' (by decide)
  · exact good_sound (a := 2899) (b := 4140) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6929) (b := 238) sub' (by decide)
  · exact good_sound (a := 6673) (b := 494) sub' (by decide)
  · exact good_sound (a := 2899) (b := 5164) sub' (by decide)
  · exact good_sound (a := 6145) (b := 2046) sub' (by decide)
  · exact absurd rfl hne

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2835) (b := 4204) sub' (by decide)
  · exact good_sound (a := 2835) (b := 4204) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3870) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3870) sub' (by decide)
  · exact good_sound (a := 2835) (b := 4204) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2963) (b := 4204) sub' (by decide)
  · exact good_sound (a := 2835) (b := 4204) sub' (by decide)
  · exact good_sound (a := 2835) (b := 4204) sub' (by decide)
  · exact good_sound (a := 3859) (b := 4204) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 4161) (b := 1806) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 819) (b := 12) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 819) (b := 4172) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1934) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1806) sub' (by decide)
  · exact good_sound (a := 4161) (b := 1806) sub' (by decide)
  · exact good_sound (a := 819) (b := 1036) sub' (by decide)
  · exact good_sound (a := 819) (b := 6220) sub' (by decide)
  · exact good_sound (a := 819) (b := 4172) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact good_sound (a := 4225) (b := 3966) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 4161) (b := 3902) sub' (by decide)
  · exact good_sound (a := 2899) (b := 44) sub' (by decide)
  · exact good_sound (a := 2899) (b := 44) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3902) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4161) (b := 4030) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3902) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3902) sub' (by decide)
  · exact good_sound (a := 2899) (b := 1068) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3902) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 2129) (b := 6062) sub' (by decide)
  · exact sound deg 3 5 _ sub' cert_1
  · exact good_sound (a := 65) (b := 8126) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_2
  · exact good_sound (a := 2897) (b := 4270) sub' (by decide)
  · exact good_sound (a := 2641) (b := 4526) sub' (by decide)
  · exact good_sound (a := 3153) (b := 4526) sub' (by decide)
  · exact good_sound (a := 2113) (b := 6078) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30373

theorem PEqualNP.Outside.L_lib_30373 : let N : List (List ℕ) := [[1, 3], [2, 8], [4, 5], [1, 2], [5, 11], [6, 12], [0, 7], [0, 1], [2, 9], [4, 10], [2, 4], [5, 6], [6, 7]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30373.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
