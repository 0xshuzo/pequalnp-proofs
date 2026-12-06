import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30356

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 8 ∧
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
  a.testBit 2 && b.testBit 8 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 12, 1, 12, 2, 0, 13, 5, 14, 15, 12, 6, 12, 8]), (10, [16, 17, 0, 0, 18, 19, 20, 21, 17, 17, 0, 22, 23, 24, 25]), (10, [16, 17, 0, 0, 18, 3, 20, 21, 17, 17, 0, 22, 4, 24, 25]), (12, [26, 27, 28, 28, 0, 0, 29, 30, 27, 31, 27, 32, 0, 33, 34]), (3, [35, 36, 37, 0, 0, 38, 39, 40, 36, 41, 36, 42, 0, 43, 44]), (8, [45, 0, 0, 46, 47, 48, 49, 50, 0, 51, 52, 53, 54, 55, 56]), (10, [57, 58, 0, 0, 18, 59, 20, 60, 58, 58, 0, 22, 7, 24, 61]), (3, [35, 62, 37, 0, 0, 38, 39, 40, 62, 41, 62, 42, 0, 43, 44]), (10, [63, 64, 0, 0, 18, 9, 20, 65, 64, 64, 0, 22, 10, 24, 11]), (12, [26, 66, 28, 28, 0, 0, 29, 30, 66, 31, 66, 32, 0, 33, 34]), (3, [35, 67, 37, 0, 0, 38, 39, 40, 67, 41, 67, 42, 0, 43, 44]), (5, [68, 69, 70, 70, 70, 0, 0, 71, 69, 72, 69, 73, 74, 75, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(10324, 22443), (10452, 22315), (10836, 21931), (11348, 21419), (124, 1923), (124, 1794), (20653, 10066), (8284, 18339), (16573, 1858), (124, 1922), (20653, 12114), (8284, 22435), (16573, 10050), (124, 18307), (4237, 18274), (2164, 5898), (4108, 18403), (18613, 5962), (4236, 18275), (4620, 17891), (6156, 18403), (18613, 14154), (20621, 1890), (141, 30578), (2164, 1802), (12, 30707), (16557, 14162), (18613, 1866), (140, 30579), (524, 30195), (2060, 30707), (18613, 10058)]
private def lf_1 : List (Nat × Nat) := [(16525, 14194), (638, 385), (10838, 20905), (20653, 8528), (8798, 16801), (16573, 320), (638, 384), (11350, 21417), (10838, 21929), (20653, 10576), (8798, 20897), (16573, 8512), (638, 16769), (4220, 1923), (4220, 1794), (12380, 18339), (4220, 1922), (4220, 18307), (6260, 1802), (16508, 1923), (16508, 1794), (16508, 1922), (18548, 5898), (18548, 1802), (189, 18242), (26708, 5930), (60, 18371), (188, 18243), (572, 17859), (2108, 18371), (4156, 18371), (8252, 18371)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 12 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 12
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
private theorem cert_0 : check 4 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 4 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30356

theorem PEqualNP.Outside.L_lib_30356 : let N : List (List ℕ) := [[7, 8], [9, 10], [3, 11], [4, 12], [5, 13], [6, 14], [0, 1], [1, 2, 8], [1, 2], [2, 3, 10], [2, 3], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30356.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
