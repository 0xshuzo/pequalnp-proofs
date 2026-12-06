import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29868

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 12 ∧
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
  a.testBit 4 && b.testBit 12 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [34, 0, 0, 35, 36, 36, 36, 36, 0, 37, 38, 39, 1]), (7, [40, 0, 2, 41, 42, 42, 42, 0, 0, 43, 44, 45, 18]), (11, [0, 46, 0, 3, 10, 47, 48, 49, 50, 46, 46, 0, 46]), (0, [0, 0, 51, 0, 51, 52, 53, 54, 55, 4, 6, 8, 56]), (1, [5, 0, 0, 57, 58, 59, 60, 61, 62, 0, 63, 64, 65]), (2, [0, 66, 0, 67, 68, 69, 70, 71, 72, 73, 74, 75, 0]), (2, [0, 76, 0, 67, 68, 77, 70, 71, 72, 78, 7, 75, 0]), (9, [79, 80, 0, 81, 82, 83, 84, 85, 86, 0, 0, 87, 80]), (2, [0, 88, 0, 67, 68, 89, 70, 71, 72, 90, 9, 75, 0]), (10, [0, 91, 92, 93, 92, 94, 95, 96, 97, 91, 0, 0, 91]), (2, [0, 11, 0, 67, 68, 98, 70, 71, 72, 12, 14, 75, 0]), (3, [99, 0, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107, 99]), (1, [73, 0, 0, 73, 13, 108, 109, 110, 111, 0, 112, 113, 73]), (3, [114, 0, 115, 0, 0, 116, 117, 118, 119, 115, 120, 121, 114]), (9, [79, 80, 0, 79, 15, 83, 84, 85, 86, 0, 0, 17, 80]), (3, [122, 0, 123, 0, 0, 124, 125, 126, 127, 16, 123, 123, 122]), (1, [74, 0, 0, 74, 115, 59, 60, 61, 62, 0, 128, 129, 65]), (10, [0, 91, 130, 131, 130, 94, 95, 96, 97, 91, 0, 0, 91]), (11, [0, 46, 0, 19, 26, 47, 48, 49, 50, 46, 46, 0, 46]), (0, [0, 0, 51, 0, 51, 52, 53, 132, 55, 20, 22, 24, 56]), (1, [21, 0, 0, 57, 58, 59, 60, 61, 62, 0, 63, 64, 65]), (2, [0, 66, 0, 67, 68, 69, 70, 133, 72, 73, 74, 75, 0]), (2, [0, 76, 0, 67, 68, 77, 70, 134, 72, 78, 23, 75, 0]), (9, [79, 80, 0, 81, 82, 83, 84, 85, 86, 0, 0, 87, 80]), (2, [0, 88, 0, 67, 68, 89, 70, 135, 72, 90, 25, 75, 0]), (10, [0, 91, 92, 93, 92, 94, 95, 96, 97, 91, 0, 0, 91]), (2, [0, 27, 0, 67, 68, 98, 70, 136, 72, 28, 30, 75, 0]), (3, [99, 0, 100, 0, 0, 101, 102, 103, 104, 105, 106, 107, 99]), (1, [73, 0, 0, 73, 29, 108, 109, 110, 111, 0, 112, 113, 73]), (3, [114, 0, 115, 0, 0, 116, 117, 118, 119, 115, 120, 121, 114]), (9, [79, 80, 0, 79, 31, 83, 84, 85, 86, 0, 0, 33, 80]), (3, [122, 0, 123, 0, 0, 124, 125, 126, 127, 32, 123, 123, 122])]
private def br_1 : List (Nat × List Nat) := [(1, [74, 0, 0, 74, 115, 59, 60, 61, 62, 0, 128, 129, 65]), (10, [0, 91, 130, 131, 130, 94, 95, 96, 97, 91, 0, 0, 91])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(505, 7686), (504, 7687), (496, 7695), (2041, 4102), (1529, 4614), (2553, 4614), (249, 7686), (248, 7687), (240, 7695), (1785, 4102), (1273, 4614), (2297, 4614), (29, 7682), (29, 8162), (29, 8130), (29, 8066), (29, 7938), (21, 7690), (117, 7690), (85, 7690), (149, 7690), (277, 7690), (3642, 4097), (533, 4106), (50, 7685), (29, 4578), (29, 4546), (29, 4482), (29, 4354), (533, 7178), (533, 6154), (29, 4098)]
private def lf_1 : List (Nat × Nat) := [(22, 7681), (28, 7683), (20, 7691), (54, 7681), (84, 7691), (148, 7691), (276, 7691), (532, 4107), (3092, 4107), (2068, 5643), (22, 7169), (54, 7169), (532, 7169), (3092, 4619), (29, 4610), (1045, 4618), (562, 7173), (29, 5090), (29, 5058), (29, 4994), (29, 4866), (1045, 6666), (22, 6145), (54, 6145), (532, 6145), (29, 5634), (1044, 6145), (2069, 5642), (29, 6114), (29, 6082), (29, 6018), (29, 5890)]
private def lf_2 : List (Nat × Nat) := [(116, 7691), (22, 4105), (3634, 4109), (22, 4585), (22, 4553), (22, 4489), (22, 4361), (22, 7689), (22, 7177), (22, 6153), (532, 4587), (532, 4555), (532, 4491), (532, 4363), (532, 7179), (532, 6155), (532, 4105), (50, 7693), (532, 4585), (532, 4553), (532, 4489), (532, 4361), (532, 7177), (532, 6153), (3092, 4105), (562, 7181), (3092, 4585), (3092, 4553), (3092, 4489), (3092, 4361), (3122, 4621), (2098, 5645)]
private def lf_3 : List (Nat × Nat) := [(1044, 6667), (1052, 6659), (405, 7690), (150, 7681), (150, 7169), (150, 6145), (404, 7691)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 34 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 34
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

private def g_s1 : Graph := extend g_0 8 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 18 (extend g_s1 7 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 249) (b := 7686) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 248) (b := 7687) sub' (by decide)
  · exact good_sound (a := 240) (b := 7695) sub' (by decide)
  · exact good_sound (a := 240) (b := 7695) sub' (by decide)
  · exact good_sound (a := 240) (b := 7695) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1785) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1273) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2297) (b := 4614) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_1

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 505) (b := 7686) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 504) (b := 7687) sub' (by decide)
  · exact good_sound (a := 496) (b := 7695) sub' (by decide)
  · exact good_sound (a := 496) (b := 7695) sub' (by decide)
  · exact good_sound (a := 496) (b := 7695) sub' (by decide)
  · exact good_sound (a := 496) (b := 7695) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2041) (b := 4102) sub' (by decide)
  · exact good_sound (a := 1529) (b := 4614) sub' (by decide)
  · exact good_sound (a := 2553) (b := 4614) sub' (by decide)
  · exact node_1 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29868

theorem PEqualNP.Outside.L_lib_29868 : let N : List (List ℕ) := [[1, 3], [2, 9], [0, 12], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [1, 2], [2, 10], [0, 11], [0, 2], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29868.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
