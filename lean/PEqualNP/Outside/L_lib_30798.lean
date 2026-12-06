import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30798

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2, 16], [2, 3, 16], [3, 11], [4, 5], [5, 6], [6, 7], [12, 13], [8, 14], [9, 10], [0, 10], [0, 15], [3, 4], [7, 8, 13], [7, 8], [8, 9], [0, 1], [3, 11]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 17).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 17) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 17) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 17 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 17 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 11 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 7, 8, 0, 0, 0, 9, 2, 10, 3, 11, 4, 12, 13, 6, 14, 15]), (9, [0, 16, 16, 16, 17, 17, 17, 17, 17, 0, 0, 17, 17, 17, 17, 18, 19]), (5, [20, 21, 21, 21, 22, 0, 0, 0, 23, 24, 25, 22, 26, 27, 28, 29, 30]), (14, [31, 32, 32, 32, 33, 32, 33, 32, 0, 0, 34, 33, 35, 36, 0, 37, 38]), (2, [39, 40, 0, 0, 41, 42, 43, 44, 45, 46, 47, 0, 48, 49, 50, 51, 5]), (16, [52, 53, 54, 0, 55, 56, 57, 58, 59, 60, 61, 0, 62, 63, 64, 65, 0]), (7, [66, 67, 67, 67, 68, 67, 68, 0, 0, 69, 70, 68, 71, 72, 0, 73, 74])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(10, 131061), (14, 131057), (38222, 84657), (34062, 97009), (33806, 97265), (38158, 92913), (42254, 88817), (32782, 98289), (65546, 65525), (17070, 114001), (15, 31728), (49838, 81233), (15, 97264), (34702, 67633), (46, 131025), (911, 2096), (34094, 96977), (34190, 68145), (33838, 97233), (38190, 92881), (42286, 88785), (34190, 84529), (32814, 98257), (911, 67632), (34318, 96497), (16558, 114513), (527, 30960), (50350, 80721), (20654, 110417), (24750, 106321), (49326, 81745), (527, 96496)]
private def lf_1 : List (Nat × Nat) := [(7, 2056), (6, 131065), (5111, 2056), (5095, 2056), (5063, 2056), (903, 2056), (775, 2056), (519, 2056), (1031, 2056), (4999, 2056), (9095, 2056), (17159, 2056), (32774, 98297), (65543, 2056), (65538, 65533), (65542, 2056), (70647, 2056), (70631, 2056), (70599, 2056), (66439, 2056), (66311, 2056), (66055, 2056), (66567, 2056), (70535, 2056), (74631, 2056), (82695, 2056), (98310, 2056), (50958, 80113), (174, 114513), (17167, 14576), (50446, 80625), (33966, 80721)]
private def lf_2 : List (Nat × Nat) := [(4270, 110417), (8366, 106321), (32942, 81745), (17167, 80112)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 7 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 7
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 17) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 17, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 17, w ≠ v → w ∉ g v →
      (∀ u < 17, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (17, []) = entry at hc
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30798

theorem PEqualNP.Outside.L_lib_30798 : let N : List (List ℕ) := [[1, 2, 16], [2, 3, 16], [3, 11], [4, 5], [5, 6], [6, 7], [12, 13], [8, 14], [9, 10], [0, 10], [0, 15], [3, 4], [7, 8, 13], [7, 8], [8, 9], [0, 1], [3, 11]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30798.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
