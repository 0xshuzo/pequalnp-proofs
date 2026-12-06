import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30876

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 6], [3, 7], [4, 9], [0, 14], [1, 2], [2, 3], [3, 8], [3, 4], [4, 10], [0, 11], [4, 12], [0, 13], [0, 4], [0, 15], [1, 16], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 5 ∧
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
  a.testBit 3 && b.testBit 5 && closed g a && closed g b &&
    (List.range 17).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 17, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 17) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 17) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [9, 1, 10, 0, 0, 10, 2, 10, 0, 11, 12, 13, 14, 15, 6, 7, 16]), (16, [0, 0, 17, 18, 18, 17, 19, 17, 17, 20, 21, 22, 23, 24, 18, 18, 0]), (16, [0, 0, 17, 18, 18, 17, 3, 17, 17, 20, 21, 22, 23, 24, 18, 18, 0]), (1, [25, 0, 0, 25, 25, 26, 0, 4, 5, 27, 28, 29, 30, 31, 32, 33, 34]), (2, [35, 36, 0, 0, 37, 38, 39, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48]), (7, [49, 50, 51, 0, 52, 51, 53, 0, 0, 54, 55, 56, 57, 58, 59, 60, 61]), (4, [0, 62, 63, 64, 0, 63, 65, 63, 63, 66, 67, 68, 69, 70, 0, 71, 72]), (14, [0, 73, 74, 75, 75, 74, 76, 74, 74, 77, 78, 79, 80, 81, 0, 0, 8]), (16, [0, 0, 82, 83, 83, 82, 84, 82, 82, 85, 86, 87, 88, 89, 90, 82, 0])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(49242, 421), (91, 420), (49242, 16293), (49242, 15781), (49242, 14757), (49242, 12709), (49242, 8613), (49242, 65957), (1611, 115124), (114712, 486), (114776, 422), (115224, 486), (117784, 486), (116760, 486), (127000, 486), (122904, 486), (27, 484), (114776, 34), (539, 484), (1051, 484), (2075, 484), (4123, 484), (8219, 484), (16411, 484), (32795, 484), (65563, 484), (49242, 37), (114776, 38), (1675, 114804), (91, 36), (155, 100), (155, 356)]
private def lf_1 : List (Nat × Nat) := [(49242, 15909), (49242, 15397), (49242, 14373), (49242, 12325), (49242, 8229), (155, 114788), (155, 98404), (155, 65636), (49242, 165), (114776, 166), (91, 164), (1803, 114932), (283, 228), (49242, 16037), (49242, 15525), (49242, 14501), (49242, 12453), (49242, 8357), (283, 114916), (283, 98532), (283, 65764), (90, 115109), (1611, 436), (24, 115175), (88, 115111), (536, 115175), (3096, 115175), (2072, 115175), (12312, 115175), (8216, 115175), (32858, 16805), (65626, 16805)]
private def lf_2 : List (Nat × Nat) := [(16474, 98725), (1611, 16820), (16408, 98791), (16472, 98727), (16920, 98791), (19480, 98791), (18456, 98791), (28696, 98791), (24600, 98791), (91, 98724), (81944, 33254), (82008, 33190), (82456, 33254), (85016, 33254), (83992, 33254), (94232, 33254), (90136, 33254), (91, 115108)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 9 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (17, [])
      decide (v < 17 ∧ (g v).length < 3) && (List.range 17).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 9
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

end PEqualNP.Outside.L_lib_30876

theorem PEqualNP.Outside.L_lib_30876 : let N : List (List ℕ) := [[1, 5], [2, 6], [3, 7], [4, 9], [0, 14], [1, 2], [2, 3], [3, 8], [3, 4], [4, 10], [0, 11], [4, 12], [0, 13], [0, 4], [0, 15], [1, 16], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30876.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
