import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30511

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [2, 11], [3, 4], [4, 12], [5, 13], [14, 15], [7, 8], [8, 16], [0, 1], [1, 2, 10], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 15], [6, 7], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 9 ∧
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
  a.testBit 6 && b.testBit 9 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [7, 0, 0, 8, 1, 9, 2, 10, 3, 11, 0, 12, 13, 6, 14, 15, 16]), (2, [17, 18, 0, 0, 0, 19, 20, 21, 22, 23, 24, 18, 25, 26, 27, 28, 29]), (13, [30, 31, 31, 31, 31, 0, 0, 32, 33, 31, 34, 31, 31, 0, 35, 36, 37]), (6, [38, 39, 40, 41, 42, 43, 0, 0, 0, 4, 44, 45, 46, 47, 48, 49, 50]), (13, [30, 31, 31, 31, 31, 0, 0, 32, 5, 31, 34, 31, 31, 0, 35, 36, 37]), (16, [0, 51, 52, 53, 54, 55, 56, 56, 0, 57, 58, 59, 60, 61, 62, 63, 0]), (4, [64, 65, 65, 65, 0, 0, 66, 67, 68, 65, 69, 65, 65, 0, 70, 71, 72])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(8670, 1537), (8534, 120489), (8542, 116385), (8542, 67201), (8670, 1536), (8534, 122537), (8542, 120481), (8542, 116353), (8542, 99969), (8670, 67073), (10714, 1541), (9681, 2566), (10586, 116389), (326, 124593), (10586, 67205), (74961, 2822), (11739, 516), (10714, 1540), (10586, 120485), (8518, 116401), (16710, 108209), (33094, 91825), (10714, 67077), (23018, 9749), (1473, 14878), (22890, 75413), (66753, 15134), (23018, 9748), (39274, 91797), (22890, 108181), (23018, 75285), (9301, 121770)]
private def lf_1 : List (Nat × Nat) := [(8286, 1793), (8284, 1793), (8280, 1793), (8272, 122799), (16480, 1793), (9300, 121771), (10332, 1793), (12368, 1793), (8256, 122815), (16448, 114623), (32832, 98239), (74837, 56234), (73950, 1793), (73948, 1793), (73944, 1793), (73936, 1793), (82144, 16159), (65728, 16159), (1345, 129726), (89322, 8981), (75996, 1793), (78032, 1793), (73920, 1793), (82112, 16159), (98496, 16159), (23018, 1557), (9665, 6686), (342, 124577), (22890, 67221), (74945, 6942), (23018, 1556), (16734, 108193)]
private def lf_2 : List (Nat × Nat) := [(33118, 91809), (23018, 67093)]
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
private theorem cert_0 : check 5 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 17, (∀ w ∈ m v, w < 17 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 17, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 5 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30511

theorem PEqualNP.Outside.L_lib_30511 : let N : List (List ℕ) := [[9, 10], [2, 11], [3, 4], [4, 12], [5, 13], [14, 15], [7, 8], [8, 16], [0, 1], [1, 2, 10], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7, 15], [6, 7], [0, 8]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30511.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
