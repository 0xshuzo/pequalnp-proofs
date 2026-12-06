import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30544

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[9, 10], [11, 12], [13, 14], [4, 15], [5, 6], [6, 16], [7, 17], [0, 8], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [6, 7], [7, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 3 && b.testBit 9 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [5, 0, 0, 6, 1, 7, 2, 8, 3, 9, 0, 10, 11, 12, 13, 14, 15, 4]), (14, [16, 17, 17, 0, 0, 18, 19, 20, 21, 17, 22, 17, 17, 17, 0, 23, 24, 25]), (4, [26, 27, 28, 29, 0, 0, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]), (17, [41, 42, 43, 44, 44, 44, 44, 0, 0, 45, 46, 47, 48, 49, 50, 51, 52, 0]), (6, [53, 54, 55, 56, 56, 57, 0, 0, 58, 59, 60, 61, 62, 63, 64, 65, 66, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(2554, 1537), (99497, 162646), (133466, 67233), (133498, 1665), (2554, 1536), (101545, 160598), (103593, 158550), (107689, 154454), (115881, 146262), (133466, 100001), (133498, 67201), (2554, 26117), (1273, 31238), (133466, 91813), (66745, 162630), (133498, 26245), (1273, 31494), (2554, 26116), (133466, 124581), (133498, 91781), (1273, 162566), (35306, 26133), (2074, 133057), (8220, 133057), (24, 133057), (166250, 26261), (2330, 132801), (34025, 31254), (35306, 26132), (2072, 133057), (4120, 133057), (8216, 133057)]
private def lf_1 : List (Nat × Nat) := [(16408, 133057), (32792, 133057), (166250, 91797), (133402, 1729), (100778, 157269), (133242, 1793), (139388, 1793), (131192, 1793), (99753, 162390), (100778, 157268), (133240, 1793), (135288, 1793), (139384, 1793), (147576, 1793), (163960, 1793), (196728, 1793), (100778, 26197), (2170, 132993), (8316, 132993), (88, 132993), (120, 132993), (2426, 132737), (230569, 31318), (100778, 26196), (2168, 132993), (4216, 132993), (8312, 132993), (16504, 132993), (32888, 132993), (65656, 132993)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 5 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 5
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 3 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30544

theorem PEqualNP.Outside.L_lib_30544 : let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 15], [5, 6], [6, 16], [7, 17], [0, 8], [0, 1], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [4, 5], [6, 7], [7, 8]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30544.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
