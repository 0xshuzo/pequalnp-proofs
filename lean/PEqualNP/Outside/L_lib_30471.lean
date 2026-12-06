import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30471

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 6], [5, 12], [3, 4], [4, 9], [1, 10], [0, 13], [2, 7], [3, 8], [2, 3], [1, 4], [1, 12], [0, 5], [5, 11], [0, 14], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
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
  a.testBit 1 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [15, 0, 1, 15, 0, 9, 15, 15, 15, 0, 16, 15, 15, 10, 12]), (14, [0, 17, 0, 18, 19, 17, 20, 21, 22, 23, 24, 2, 6, 17, 0]), (12, [25, 3, 26, 27, 28, 0, 29, 30, 31, 27, 32, 0, 0, 33, 34]), (1, [35, 0, 36, 37, 38, 0, 39, 40, 41, 42, 43, 44, 0, 4, 5]), (5, [0, 45, 46, 47, 48, 0, 49, 50, 51, 52, 53, 54, 54, 0, 55]), (11, [0, 56, 57, 58, 59, 0, 60, 61, 62, 63, 64, 0, 65, 66, 67]), (1, [35, 0, 36, 37, 38, 0, 39, 40, 41, 42, 43, 68, 0, 7, 8]), (5, [0, 45, 46, 47, 48, 0, 49, 50, 51, 52, 53, 54, 54, 0, 55]), (13, [0, 69, 70, 71, 72, 69, 73, 74, 75, 76, 77, 78, 78, 0, 0]), (1, [79, 0, 80, 81, 38, 0, 82, 83, 84, 42, 43, 44, 0, 85, 86]), (1, [79, 0, 80, 81, 38, 0, 82, 83, 84, 42, 43, 44, 0, 11, 86]), (5, [0, 87, 88, 47, 89, 0, 49, 50, 90, 52, 91, 54, 54, 0, 92]), (1, [79, 0, 80, 81, 38, 0, 82, 83, 84, 42, 43, 44, 0, 13, 14]), (5, [0, 93, 94, 47, 95, 0, 49, 50, 96, 52, 97, 54, 54, 0, 98]), (13, [0, 99, 100, 71, 101, 99, 73, 74, 102, 76, 103, 78, 78, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(24630, 7113), (24630, 8137), (24610, 8157), (25130, 7637), (24626, 7117), (25322, 7189), (25258, 7253), (25386, 7253), (25122, 7645), (25634, 7117), (26658, 6109), (747, 5140), (26658, 5660), (559, 5136), (26658, 6108), (26658, 6044), (747, 5396), (55, 5120), (747, 29716), (747, 21524), (23, 30752), (22, 30752), (26, 30752), (18, 31725), (86, 30752), (154, 30752), (278, 30752), (514, 32253), (1026, 31725), (2763, 29748), (34, 8157), (8907, 7220)]
private def lf_1 : List (Nat × Nat) := [(554, 7637), (50, 7117), (746, 7189), (682, 7253), (810, 7253), (546, 7645), (1058, 7117), (8215, 6176), (8215, 22560), (18434, 14333), (747, 7188), (18954, 13813), (559, 7184), (19146, 13365), (19082, 13429), (747, 7444), (18946, 13821), (55, 7168), (55, 6144), (55, 30720), (55, 22528), (2071, 28704), (8226, 8157), (17099, 15412), (8746, 7637), (8242, 7117), (8938, 7189), (8874, 7253), (9002, 7253), (8738, 7645), (9250, 7117), (16407, 14368)]
private def lf_2 : List (Nat × Nat) := [(715, 31796), (22, 31721), (522, 32245), (714, 31797), (650, 31861), (278, 31465), (24598, 7145), (16406, 15337), (34, 32733), (54, 31689), (50, 31693), (310, 31433), (1058, 31693), (16438, 15305), (34, 24541), (54, 23497), (50, 23501), (310, 23241), (1058, 23501), (8907, 23604), (8226, 24541), (8246, 23497), (8242, 23501), (8502, 23241), (9250, 23501)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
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

end PEqualNP.Outside.L_lib_30471

theorem PEqualNP.Outside.L_lib_30471 : let N : List (List ℕ) := [[2, 6], [5, 12], [3, 4], [4, 9], [1, 10], [0, 13], [2, 7], [3, 8], [2, 3], [1, 4], [1, 12], [0, 5], [5, 11], [0, 14], [0, 2]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30471.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
