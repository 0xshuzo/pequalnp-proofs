import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30816

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 9], [10, 11], [4, 5], [5, 6], [6, 12], [7, 13], [8, 14], [15, 16], [2, 3], [3, 4, 11], [3, 4], [6, 7], [7, 8], [0, 8], [0, 1, 16], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 11 ∧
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
  a.testBit 4 && b.testBit 11 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 6, 2, 7, 3, 7, 0, 0, 8, 9, 4, 7, 0, 10, 5, 11, 12]), (14, [0, 13, 14, 15, 16, 15, 16, 16, 0, 17, 18, 15, 15, 19, 0, 20, 21]), (0, [0, 0, 0, 22, 23, 22, 23, 23, 23, 24, 25, 22, 22, 26, 27, 23, 28]), (11, [29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 37, 0, 38, 39, 40, 41, 42]), (11, [43, 44, 45, 0, 0, 46, 47, 48, 49, 50, 51, 0, 52, 53, 54, 55, 56]), (7, [57, 58, 59, 60, 61, 60, 61, 0, 0, 62, 63, 60, 60, 64, 0, 65, 66])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(34261, 6698), (34263, 6184), (17621, 105258), (34263, 6696), (17621, 113450), (67029, 39466), (34261, 72234), (42325, 23210), (17620, 6699), (42327, 22696), (16592, 7727), (42327, 23208), (17616, 6703), (24784, 7727), (75093, 55978), (42325, 88746), (42326, 22697), (33233, 7212), (42326, 23209), (34257, 6188), (41425, 7212), (49617, 7212), (98769, 7212), (4144, 3591), (4144, 3590), (4144, 3076), (41818, 23717), (4144, 126919), (4144, 118663), (4144, 102151), (4144, 3588), (4144, 3072)]
private def lf_1 : List (Nat × Nat) := [(41850, 23685), (4144, 126855), (4144, 118535), (4144, 101895), (4144, 69127), (33786, 3077), (5168, 2566), (33787, 3076), (33755, 7200), (5168, 125895), (41850, 19589), (5168, 101127), (5168, 2564), (33787, 3072), (33787, 7168), (5168, 125831), (33786, 19461), (66554, 35845), (33786, 68613), (1237, 121642), (42325, 6826), (1236, 121643), (42327, 6312), (208, 122671), (42327, 6824), (1232, 121647), (8400, 122671), (34005, 88874), (66773, 56106)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 6 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 6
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
private theorem cert_0 : check 3 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30816

theorem PEqualNP.Outside.L_lib_30816 : let N : List (List ℕ) := [[1, 2], [2, 9], [10, 11], [4, 5], [5, 6], [6, 12], [7, 13], [8, 14], [15, 16], [2, 3], [3, 4, 11], [3, 4], [6, 7], [7, 8], [0, 8], [0, 1, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30816.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
