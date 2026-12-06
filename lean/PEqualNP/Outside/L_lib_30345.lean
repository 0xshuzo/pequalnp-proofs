import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30345

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 13 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 19, 1, 20, 2, 0, 0, 14, 15, 21, 22, 17, 23, 24, 18, 25]), (9, [26, 0, 0, 27, 28, 26, 28, 26, 26, 0, 29, 30, 31, 26, 28, 28]), (13, [32, 33, 34, 35, 3, 0, 36, 37, 38, 39, 40, 41, 42, 0, 0, 43]), (11, [44, 4, 44, 0, 0, 44, 7, 44, 44, 44, 8, 0, 45, 46, 44, 12]), (15, [0, 0, 47, 48, 49, 5, 49, 50, 51, 52, 53, 54, 55, 49, 56, 0]), (4, [57, 58, 59, 60, 0, 0, 0, 61, 62, 63, 64, 65, 66, 67, 68, 6]), (6, [0, 69, 70, 71, 72, 73, 0, 74, 75, 76, 77, 78, 79, 72, 73, 0]), (4, [80, 81, 82, 60, 0, 0, 0, 83, 84, 85, 64, 86, 66, 67, 87, 88]), (15, [0, 0, 47, 48, 49, 9, 49, 50, 51, 52, 11, 54, 55, 49, 89, 0]), (4, [57, 58, 59, 60, 0, 0, 0, 61, 62, 63, 90, 65, 66, 67, 87, 10]), (6, [0, 69, 70, 71, 72, 73, 0, 74, 75, 76, 91, 78, 79, 72, 73, 0]), (1, [92, 0, 0, 93, 94, 92, 94, 92, 92, 95, 0, 96, 97, 94, 92, 94]), (4, [80, 81, 82, 60, 0, 0, 0, 83, 84, 85, 64, 86, 66, 67, 87, 13]), (6, [0, 98, 70, 99, 100, 73, 0, 74, 75, 101, 102, 78, 103, 100, 73, 0]), (0, [0, 0, 104, 105, 106, 107, 106, 0, 108, 109, 110, 111, 112, 107, 106, 106]), (7, [113, 0, 114, 115, 116, 113, 116, 0, 0, 16, 117, 118, 119, 113, 116, 116]), (9, [120, 0, 0, 27, 121, 120, 121, 120, 26, 0, 29, 122, 31, 120, 121, 121]), (2, [123, 124, 0, 0, 124, 123, 124, 123, 123, 125, 124, 0, 126, 123, 124, 124]), (13, [32, 33, 34, 35, 127, 0, 127, 37, 38, 39, 40, 41, 42, 0, 0, 43])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(13354, 52181), (12328, 53207), (13866, 51669), (13352, 52183), (12320, 53215), (8224, 57311), (46122, 19413), (9121, 56414), (13225, 52310), (12332, 50129), (14249, 51286), (12332, 52177), (13217, 52318), (12303, 16432), (12302, 16432), (12300, 16432), (12296, 53239), (12367, 16432), (12430, 16432), (12556, 16432), (12814, 16432), (13324, 16432), (14344, 16432), (12288, 53247), (45071, 16432), (42074, 19365), (14757, 50266), (10661, 54362), (13355, 51284), (41048, 20391), (41040, 20391), (13355, 52180)]
private def lf_1 : List (Nat × Nat) := [(13355, 52052), (13355, 51796), (42072, 19367), (12335, 51280), (45136, 20391), (10279, 49232), (8223, 49248), (8222, 49248), (8220, 49248), (8216, 53223), (8350, 49248), (8476, 49248), (8734, 49248), (9240, 52199), (10256, 49248), (12304, 53223), (8208, 53223), (10279, 16400), (13418, 52117), (13355, 18516), (8280, 20391), (8272, 20391), (40991, 16480), (13355, 19412), (13355, 19284), (13355, 19028), (9304, 19367), (12335, 18512), (12368, 20391), (46186, 19349), (9242, 52197), (13355, 18452)]
private def lf_2 : List (Nat × Nat) := [(13355, 19348), (13355, 19220), (9754, 51685), (12335, 18448), (12335, 16400), (42010, 19429), (12335, 49232), (9240, 49248), (13416, 52119), (42072, 17315), (41050, 20389), (41042, 20389), (41554, 19877), (12717, 51282), (45138, 20389), (9306, 52133), (8280, 53159), (8272, 53159), (9818, 51621), (9304, 52135), (12368, 53159), (13482, 51285), (12329, 52310), (12462, 49233), (8225, 56414), (13482, 52053), (13482, 51797), (13353, 51286), (12462, 51281), (12321, 52318), (8353, 56414), (14122, 51413)]
private def lf_3 : List (Nat × Nat) := [(12457, 52310), (12588, 49361), (13481, 51286), (12588, 51409), (12449, 52318), (8865, 56414), (12588, 49873), (12588, 51921), (8613, 54362), (14376, 51159), (9125, 54362), (12709, 50266), (8287, 16416)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 19 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 19
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 14 (extend g_0 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 15 (extend g_0 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 17 (extend g_0 5 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 18 (extend g_0 5 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 13354) (b := 52181) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 12328) (b := 53207) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 14 _ sub' cert_2
  · exact sound deg 3 15 _ sub' cert_3
  · exact good_sound (a := 13866) (b := 51669) sub' (by decide)
  · exact good_sound (a := 13352) (b := 52183) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_4
  · exact good_sound (a := 12320) (b := 53215) sub' (by decide)
  · exact good_sound (a := 8224) (b := 57311) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_5
  · exact good_sound (a := 46122) (b := 19413) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30345

theorem PEqualNP.Outside.L_lib_30345 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30345.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
