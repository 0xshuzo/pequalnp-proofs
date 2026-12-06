import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30358

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 13], [5, 6], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 8 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [16, 1, 17, 0, 0, 18, 2, 19, 17, 3, 8, 17, 0, 20, 21]), (6, [0, 0, 22, 23, 23, 24, 0, 25, 22, 26, 27, 22, 22, 28, 29]), (4, [30, 31, 32, 33, 0, 0, 0, 34, 32, 35, 36, 32, 32, 37, 38]), (6, [0, 0, 22, 23, 23, 24, 0, 25, 22, 4, 27, 22, 22, 28, 29]), (4, [30, 39, 32, 40, 0, 0, 0, 34, 32, 5, 41, 32, 32, 42, 38]), (1, [43, 0, 0, 44, 44, 44, 44, 45, 46, 0, 47, 6, 7, 48, 49]), (2, [50, 51, 0, 0, 52, 53, 54, 55, 56, 57, 58, 0, 59, 60, 61]), (11, [62, 63, 64, 0, 65, 66, 67, 68, 64, 69, 70, 0, 0, 71, 72]), (6, [0, 0, 22, 23, 23, 24, 0, 25, 22, 9, 12, 22, 22, 28, 29]), (1, [73, 0, 0, 74, 74, 74, 74, 75, 46, 0, 76, 10, 11, 77, 78]), (2, [50, 51, 0, 0, 79, 53, 54, 55, 56, 57, 58, 0, 80, 60, 61]), (11, [62, 63, 64, 0, 81, 66, 67, 68, 64, 69, 70, 0, 0, 71, 72]), (4, [82, 83, 83, 40, 0, 0, 0, 84, 83, 83, 13, 83, 83, 42, 85]), (9, [86, 87, 0, 88, 88, 89, 90, 91, 87, 0, 0, 14, 15, 92, 93]), (2, [94, 95, 0, 0, 96, 97, 98, 99, 95, 95, 100, 0, 101, 102, 103]), (11, [104, 105, 105, 0, 106, 107, 108, 109, 105, 105, 110, 0, 0, 111, 112])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(1658, 6533), (1659, 6404), (1626, 22949), (1659, 6532), (1626, 31141), (1658, 22917), (26155, 6484), (88, 7942), (120, 7942), (26155, 6612), (1656, 6406), (1144, 6918), (8312, 7942), (16504, 7942), (9834, 6549), (1562, 6597), (9835, 6420), (24, 8135), (9835, 6548), (1560, 6599), (1048, 7111), (8216, 8135), (9834, 22933), (9832, 6422), (24, 7942), (1048, 6918), (8216, 7942), (123, 7940), (122, 7940), (251, 7940), (636, 258), (1147, 6916)]
private def lf_1 : List (Nat × Nat) := [(8315, 7940), (16507, 7940), (2170, 389), (1656, 262), (10347, 1812), (2138, 16805), (18491, 1860), (2171, 388), (2171, 260), (2171, 1796), (2171, 1284), (2171, 5892), (2138, 24997), (2170, 16773), (4218, 2437), (1656, 2310), (4219, 2308), (12395, 3860), (4186, 18853), (20539, 3908), (4219, 2436), (4219, 3844), (4219, 3332), (4186, 27045), (4218, 18821), (123, 7428), (122, 7428), (251, 7428), (25643, 6996), (8315, 7428), (16507, 7428), (26667, 1876)]
private def lf_2 : List (Nat × Nat) := [(2171, 5380), (28715, 3924), (9320, 7063), (9320, 6934), (9320, 7062), (9320, 23447), (1048, 899), (1048, 770), (635, 7428), (1048, 17379), (1048, 963), (1048, 898), (1048, 25571), (1048, 17347), (1048, 903), (1048, 774), (10859, 1300), (1048, 17383), (1048, 967), (1048, 902), (2683, 1284), (2683, 5380), (1048, 25575), (1048, 17351), (1048, 2951), (1048, 2822), (12907, 3348), (1048, 19431), (1048, 3015), (1048, 2950), (4731, 3332), (1048, 27623)]
private def lf_3 : List (Nat × Nat) := [(1048, 19399)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 16 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 16
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30358

theorem PEqualNP.Outside.L_lib_30358 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 13], [5, 6], [6, 14], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 12], [3, 4], [4, 5], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30358.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
