import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30266

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 11 ∧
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
  a.testBit 0 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 13, 1, 14, 2, 15, 16, 17, 18, 3, 15, 15, 4, 7, 0]), (10, [19, 19, 0, 0, 20, 21, 22, 23, 24, 25, 0, 22, 22, 26, 27, 22]), (3, [28, 28, 28, 0, 0, 0, 29, 30, 31, 32, 33, 29, 29, 34, 35, 29]), (1, [36, 0, 0, 37, 38, 39, 40, 41, 42, 43, 0, 40, 40, 44, 45, 40]), (3, [28, 28, 28, 0, 0, 0, 29, 30, 31, 32, 33, 29, 29, 5, 35, 29]), (5, [46, 46, 46, 46, 47, 0, 0, 48, 49, 50, 51, 52, 52, 0, 53, 6]), (6, [0, 54, 55, 56, 57, 58, 0, 59, 60, 61, 62, 63, 63, 64, 65, 0]), (3, [28, 28, 28, 0, 0, 0, 29, 30, 31, 32, 33, 29, 29, 8, 10, 29]), (5, [66, 66, 66, 66, 67, 0, 0, 68, 69, 70, 71, 52, 52, 0, 72, 9]), (6, [0, 54, 55, 56, 57, 58, 0, 59, 60, 61, 62, 63, 63, 64, 65, 0]), (10, [73, 73, 0, 0, 74, 75, 75, 76, 77, 78, 0, 75, 75, 75, 11, 75]), (13, [79, 79, 79, 79, 80, 81, 0, 82, 83, 84, 85, 81, 81, 0, 0, 12]), (6, [0, 86, 87, 88, 89, 90, 0, 91, 92, 93, 94, 90, 90, 90, 95, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(25643, 38996), (24623, 38992), (24639, 38976), (25643, 39892), (25643, 39764), (25643, 39508), (1027, 63608), (25005, 40018), (25635, 39000), (25021, 40002), (1155, 63608), (1795, 63608), (1539, 63608), (25603, 39032), (17411, 47224), (15, 63584), (25013, 40010), (143, 63584), (271, 63584), (527, 63584), (1039, 63584), (24591, 39008), (16399, 47200), (3, 64636), (24619, 40020), (25005, 38994), (24611, 40028), (25021, 38978), (131, 64636), (771, 64636), (515, 64636), (24579, 40060)]
private def lf_1 : List (Nat × Nat) := [(16387, 48252), (47, 63552), (63, 63552), (191, 63552), (319, 63552), (575, 63552), (1087, 63552), (8271, 6176), (16447, 47168), (33205, 31818), (33835, 6228), (32823, 30792), (32815, 6224), (24591, 6240), (33835, 7124), (33835, 6996), (33835, 6740), (32823, 31816), (32831, 6208), (32831, 30784), (32831, 22592), (47, 55360), (63, 55360), (191, 55360), (319, 55360), (575, 55360), (1087, 55360), (16821, 48202), (1027, 63584), (16781, 48242), (16781, 48226), (1155, 63584)]
private def lf_2 : List (Nat × Nat) := [(1795, 63584), (1539, 63584), (8255, 55360), (16399, 14384), (16399, 14368), (8383, 55360), (8511, 55360), (8767, 55360), (9279, 55360), (41405, 23618), (17411, 14460), (41015, 22600), (16399, 14448), (16399, 14432), (17411, 15356), (17411, 15228), (17411, 14972), (41023, 23616), (41023, 22592)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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
private theorem cert_0 : check 6 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30266

theorem PEqualNP.Outside.L_lib_30266 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 11], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 3], [5, 12], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30266.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
