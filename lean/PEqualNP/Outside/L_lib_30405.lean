import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30405

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [4, 5], [1, 9], [6, 7], [5, 11], [6, 12], [7, 13], [8, 14], [0, 1], [4, 10], [1, 4], [5, 6], [3, 6], [7, 8], [8, 15], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 3 ∧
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
  a.testBit 2 && b.testBit 3 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [17, 1, 18, 2, 18, 7, 18, 0, 0, 18, 19, 18, 14, 0, 20, 21]), (8, [0, 0, 22, 23, 22, 24, 22, 23, 0, 22, 25, 22, 26, 22, 23, 23]), (12, [27, 28, 28, 0, 28, 28, 0, 29, 30, 31, 32, 33, 0, 3, 34, 35]), (0, [0, 0, 0, 36, 37, 38, 39, 36, 4, 40, 41, 42, 43, 6, 36, 36]), (6, [44, 45, 45, 46, 45, 45, 0, 0, 5, 47, 48, 49, 50, 0, 51, 52]), (15, [0, 53, 53, 54, 53, 53, 55, 54, 0, 56, 57, 58, 59, 60, 54, 0]), (6, [44, 61, 61, 46, 61, 61, 0, 0, 62, 63, 64, 65, 66, 0, 51, 52]), (8, [0, 0, 22, 23, 22, 8, 22, 23, 0, 22, 25, 22, 26, 22, 23, 23]), (1, [67, 0, 68, 69, 0, 0, 9, 70, 71, 72, 73, 11, 74, 13, 75, 76]), (12, [77, 10, 78, 0, 78, 78, 0, 79, 80, 78, 81, 82, 0, 83, 84, 85]), (0, [0, 0, 0, 86, 87, 38, 86, 86, 86, 88, 89, 90, 91, 86, 86, 86]), (11, [92, 93, 93, 94, 95, 0, 0, 96, 97, 98, 99, 0, 100, 12, 101, 102]), (6, [103, 104, 104, 105, 104, 106, 0, 0, 107, 108, 109, 104, 110, 0, 111, 112]), (6, [103, 104, 104, 113, 104, 114, 0, 0, 115, 108, 109, 104, 116, 0, 111, 112]), (5, [117, 118, 118, 119, 120, 0, 0, 121, 122, 123, 124, 125, 0, 15, 126, 127]), (0, [0, 0, 0, 36, 128, 38, 129, 36, 130, 131, 132, 133, 43, 16, 36, 36]), (6, [44, 134, 134, 135, 134, 134, 0, 0, 136, 137, 138, 139, 66, 0, 51, 52])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(10837, 53674), (10836, 53675), (11860, 53675), (59989, 4522), (43605, 20906), (11092, 53419), (8310, 49544), (10326, 53672), (12116, 53419), (8310, 53640), (4151, 8264), (4150, 8264), (4534, 8264), (4406, 8264), (4662, 8264), (5174, 8264), (6198, 8264), (20790, 8264), (36919, 8264), (8566, 49289), (12582, 51417), (10582, 53417), (12598, 49353), (12582, 52953), (12582, 52441), (12598, 51401), (8566, 53385), (2645, 61866), (118, 49545), (12598, 72), (630, 49545), (1142, 49545)]
private def lf_1 : List (Nat × Nat) := [(2166, 49545), (4214, 49545), (51797, 12714), (35413, 29098), (61622, 329), (374, 49288), (12598, 49352), (62134, 329), (62646, 329), (12598, 51400), (374, 61576), (374, 57480), (118, 57737), (374, 57481), (630, 57737), (1142, 57737), (2166, 57737), (4214, 57737), (7, 61928), (6, 61928), (8820, 49547), (390, 12392), (262, 12392), (1542, 61928), (1030, 61928), (8820, 53643), (16646, 12392), (32775, 29160), (4661, 57802), (4660, 57803), (53941, 8522), (4916, 57547)]
private def lf_2 : List (Nat × Nat) := [(5684, 57803), (6708, 57803), (12852, 49611), (53813, 8650), (37429, 25034), (4150, 57801), (4134, 59865), (4134, 61401), (4134, 60889), (4150, 59849), (8310, 53641), (2071, 61928), (2054, 61928), (8820, 51595), (2070, 61928), (2454, 12392), (2326, 12392), (2582, 61928), (3094, 61928), (8820, 55691), (18710, 12392), (34839, 29160), (2135, 53672), (2134, 53672), (10518, 72), (10518, 4200), (59543, 4456), (2646, 53672), (3158, 53672), (10518, 4168), (51287, 4520), (34903, 20904)]
private def lf_3 : List (Nat × Nat) := [(8454, 72), (8454, 4200), (57479, 4456), (8454, 4168), (55, 12360), (38, 12360), (14932, 49579), (54, 12360), (438, 12360), (310, 12360), (566, 12360), (1078, 12360), (2102, 12360), (16694, 12360), (32823, 12360), (8486, 51417), (8502, 49353), (12406, 49545), (8486, 52953), (8486, 52441), (8502, 51401), (118, 61833), (8502, 72), (374, 61577), (630, 61833), (1142, 61833), (2166, 61833)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 17 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 17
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

end PEqualNP.Outside.L_lib_30405

theorem PEqualNP.Outside.L_lib_30405 : let N : List (List ℕ) := [[1, 2], [4, 5], [1, 9], [6, 7], [5, 11], [6, 12], [7, 13], [8, 14], [0, 1], [4, 10], [1, 4], [5, 6], [3, 6], [7, 8], [8, 15], [0, 8]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30405.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
