import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30360

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 10 ∧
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
  a.testBit 7 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 13, 0, 0, 14, 2, 15, 3, 16, 17, 0, 18, 19, 12, 20]), (13, [0, 21, 22, 23, 22, 23, 0, 22, 24, 25, 23, 26, 27, 0, 28]), (3, [29, 30, 31, 0, 0, 0, 32, 31, 31, 33, 34, 35, 36, 37, 38]), (12, [39, 4, 40, 7, 40, 0, 0, 40, 40, 41, 10, 40, 0, 42, 11]), (14, [0, 0, 43, 44, 43, 44, 44, 43, 5, 43, 44, 43, 43, 44, 0]), (1, [45, 0, 0, 46, 47, 48, 49, 50, 6, 51, 0, 52, 53, 54, 55]), (0, [0, 56, 57, 57, 57, 57, 57, 0, 0, 58, 57, 57, 57, 57, 57]), (1, [59, 0, 0, 8, 60, 61, 62, 50, 63, 51, 0, 64, 65, 66, 55]), (11, [67, 68, 68, 0, 0, 69, 70, 68, 71, 72, 73, 0, 9, 74, 75]), (4, [76, 77, 78, 79, 0, 0, 80, 77, 81, 82, 79, 78, 0, 83, 84]), (1, [59, 0, 0, 85, 60, 61, 62, 50, 63, 51, 0, 64, 65, 66, 55]), (6, [0, 86, 87, 88, 87, 88, 0, 87, 89, 90, 88, 87, 87, 88, 0]), (5, [91, 92, 93, 94, 95, 0, 0, 93, 93, 96, 94, 97, 98, 0, 99])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(509, 1026), (8621, 21586), (8637, 17474), (765, 1282), (509, 1538), (8621, 23634), (8637, 21570), (509, 17410), (6613, 9258), (8892, 1283), (6359, 9256), (6869, 9514), (6613, 9770), (10940, 1283), (12988, 1283), (6613, 25642), (397, 25698), (2549, 1034), (396, 25698), (10677, 17482), (908, 25698), (2295, 1032), (2444, 25698), (10677, 21578), (8589, 17506), (2549, 17418), (6549, 25706), (6548, 25706), (7060, 25706), (14741, 17514), (23252, 9515), (6294, 25704)]
private def lf_1 : List (Nat × Nat) := [(131, 32636), (8363, 24404), (4242, 28525), (8355, 24412), (16578, 16189), (130, 32637), (642, 32125), (6290, 26477), (4226, 28541), (8323, 24444), (16514, 16253), (22996, 9259), (386, 31869), (386, 32381), (131, 7196), (20690, 12077), (227, 7196), (195, 7196), (386, 7196), (22738, 10029), (20674, 12093), (8323, 7196), (2183, 5144), (2182, 5144), (2279, 5144), (2247, 5144), (2438, 5144), (2694, 5144), (4250, 3076), (10375, 5144), (18566, 5144), (16618, 3861)]
private def lf_2 : List (Nat × Nat) := [(154, 32613), (235, 3092), (6375, 1048), (16602, 16165), (235, 3860), (666, 32101), (16618, 12053), (16538, 16229), (235, 7188), (22933, 9322), (6868, 9515), (22678, 9320), (23189, 9578), (22933, 9834), (445, 25666), (6613, 1066), (428, 25666), (6359, 1064), (444, 25666), (956, 25666), (2492, 25666), (4540, 25666), (6613, 17450)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 13 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 13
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

end PEqualNP.Outside.L_lib_30360

theorem PEqualNP.Outside.L_lib_30360 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30360.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
