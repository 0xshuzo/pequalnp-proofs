import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30318

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 9], [4, 5], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [3, 10], [3, 4], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 6 ∧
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
  a.testBit 5 && b.testBit 6 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [43, 1, 43, 0, 0, 43, 18, 43, 43, 43, 0, 43, 37]), (12, [0, 0, 44, 45, 46, 2, 47, 48, 49, 50, 51, 17, 0]), (6, [0, 3, 52, 53, 54, 9, 0, 55, 56, 57, 58, 16, 0]), (8, [59, 0, 0, 60, 61, 59, 4, 59, 0, 7, 8, 59, 62]), (11, [0, 63, 64, 65, 66, 67, 0, 5, 6, 68, 69, 0, 70]), (0, [0, 0, 71, 72, 73, 74, 75, 0, 76, 77, 78, 74, 79]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 80, 87]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 0, 91, 88, 92]), (9, [93, 94, 93, 0, 95, 93, 94, 93, 93, 0, 0, 93, 96]), (8, [59, 0, 0, 60, 61, 59, 10, 59, 0, 13, 14, 59, 15]), (11, [0, 63, 64, 65, 66, 67, 0, 11, 12, 68, 69, 0, 70]), (0, [0, 0, 71, 72, 73, 74, 75, 0, 76, 77, 78, 74, 75]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 80, 84]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 0, 91, 88, 89]), (9, [93, 94, 93, 0, 95, 93, 94, 93, 93, 0, 0, 93, 94]), (11, [0, 63, 64, 65, 66, 67, 0, 97, 98, 68, 69, 0, 70]), (5, [99, 100, 101, 102, 103, 0, 0, 104, 105, 106, 107, 0, 108]), (5, [109, 100, 110, 102, 103, 0, 0, 111, 112, 113, 114, 0, 115]), (12, [0, 0, 44, 19, 46, 20, 47, 48, 49, 50, 51, 36, 0]), (1, [116, 0, 0, 0, 117, 116, 118, 119, 120, 121, 122, 116, 118]), (6, [0, 21, 52, 27, 54, 28, 0, 55, 56, 57, 58, 35, 0]), (8, [59, 0, 0, 60, 61, 59, 22, 59, 0, 25, 26, 59, 62]), (11, [0, 63, 64, 65, 66, 67, 0, 23, 24, 68, 69, 0, 70]), (0, [0, 0, 71, 72, 73, 74, 75, 0, 76, 77, 78, 74, 79]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 80, 87]), (2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 0, 91, 88, 92]), (9, [93, 94, 93, 0, 95, 93, 94, 93, 93, 0, 0, 93, 96]), (1, [123, 0, 0, 0, 117, 123, 118, 124, 125, 121, 122, 123, 126]), (8, [59, 0, 0, 60, 61, 59, 29, 59, 0, 32, 33, 59, 34]), (11, [0, 63, 64, 65, 66, 67, 0, 30, 31, 68, 69, 0, 70]), (0, [0, 0, 71, 72, 73, 74, 75, 0, 76, 77, 78, 74, 75]), (7, [80, 0, 81, 82, 83, 80, 84, 0, 0, 85, 86, 80, 84])]
private def br_1 : List (Nat × List Nat) := [(2, [88, 89, 0, 0, 90, 88, 89, 88, 88, 0, 91, 88, 89]), (9, [93, 94, 93, 0, 95, 93, 94, 93, 93, 0, 0, 93, 94]), (11, [0, 63, 64, 65, 66, 67, 0, 97, 98, 68, 69, 0, 70]), (5, [99, 100, 101, 102, 103, 0, 0, 104, 105, 106, 107, 0, 108]), (5, [109, 100, 110, 102, 103, 0, 0, 111, 112, 113, 114, 0, 115]), (6, [0, 127, 52, 128, 54, 38, 0, 55, 56, 57, 58, 42, 0]), (12, [0, 0, 44, 39, 46, 40, 47, 48, 49, 50, 51, 41, 0]), (1, [116, 0, 0, 0, 117, 116, 118, 119, 120, 121, 122, 116, 118]), (11, [0, 63, 129, 65, 66, 67, 0, 130, 131, 132, 133, 0, 70]), (5, [109, 100, 110, 102, 103, 0, 0, 111, 112, 113, 114, 0, 115]), (5, [99, 100, 101, 102, 103, 0, 0, 104, 105, 106, 107, 0, 134])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(4005, 4186), (2091, 5716), (3623, 4184), (2091, 4176), (2091, 4160), (2091, 6100), (2091, 5972), (2091, 5712), (2091, 5200), (2091, 1620), (3623, 88), (2091, 80), (2091, 2004), (2091, 1876), (2091, 1616), (2091, 1104), (2465, 5726), (2473, 5718), (2481, 5702), (6561, 1630), (2090, 6101), (2092, 4545), (2088, 6103), (2096, 6087), (2080, 6111), (2600, 4545), (3112, 4545), (6176, 2015), (2218, 5717), (2089, 5718), (2097, 5702), (2081, 5726)]
private def lf_1 : List (Nat × Nat) := [(2218, 4161), (2218, 5973), (2218, 5713), (2218, 5201), (6177, 1630), (2209, 5726), (2346, 5845), (2217, 5718), (2225, 5702), (2346, 4289), (2346, 5841), (2346, 5329), (6305, 1630), (2469, 4186), (2985, 4166), (2985, 4182), (2985, 5206), (6565, 90), (2981, 4186), (3497, 4678), (3497, 4694), (7077, 90), (6560, 1631), (6432, 1759), (43, 2112), (42, 8149), (44, 2112), (40, 8151), (48, 8135), (170, 2112), (298, 2112), (552, 2112)]
private def lf_2 : List (Nat × Nat) := [(1064, 2112), (4128, 4063), (43, 6208), (44, 6208), (170, 6208), (298, 6208), (552, 6208), (1064, 6208), (4138, 2005), (2083, 4184), (2477, 4178), (2477, 4162), (2211, 4184), (2339, 4184), (2477, 5714), (2477, 5202), (2083, 88), (2211, 88), (2339, 88), (6179, 88), (8101, 90), (7719, 88), (7716, 475), (8100, 91), (7972, 219), (7712, 479), (7200, 991), (4139, 2112)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 43 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 43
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
private theorem cert_0 : check 6 1 (extend g_0 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 18 (extend g_0 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 37 (extend g_0 10 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact sound deg 6 1 _ sub' cert_0
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_1
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4005) (b := 4186) sub' (by decide)
  · exact sound deg 4 37 _ sub' cert_2

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30318

theorem PEqualNP.Outside.L_lib_30318 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 9], [4, 5], [5, 6], [6, 11], [0, 12], [1, 8], [1, 2], [3, 10], [3, 4], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30318.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
