import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30365

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [3, 9], [7, 11], [2, 7], [5, 12], [0, 1], [1, 8], [4, 5], [1, 3], [3, 10], [2, 3], [4, 7], [5, 13], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(8, [15, 0, 15, 0, 15, 1, 15, 9, 0, 16, 17, 15, 15, 15]), (7, [18, 19, 2, 20, 0, 0, 21, 0, 22, 23, 24, 8, 25, 26]), (13, [0, 27, 28, 29, 28, 0, 3, 4, 7, 30, 31, 28, 28, 0]), (0, [0, 0, 32, 33, 32, 34, 0, 34, 35, 36, 37, 32, 32, 32]), (11, [38, 39, 40, 41, 0, 42, 43, 0, 44, 45, 46, 0, 5, 6]), (4, [47, 48, 49, 50, 0, 0, 51, 52, 53, 54, 55, 49, 0, 56]), (12, [57, 58, 59, 60, 59, 0, 61, 62, 63, 64, 65, 59, 0, 0]), (6, [66, 0, 66, 67, 66, 68, 0, 68, 0, 69, 70, 66, 66, 66]), (2, [71, 72, 0, 73, 74, 75, 76, 0, 77, 78, 79, 0, 80, 81]), (13, [0, 27, 28, 29, 28, 0, 10, 11, 14, 30, 31, 28, 28, 0]), (0, [0, 0, 32, 33, 32, 34, 0, 34, 35, 36, 37, 32, 32, 32]), (11, [38, 39, 40, 41, 0, 42, 43, 0, 44, 45, 46, 0, 12, 13]), (4, [82, 48, 49, 50, 0, 0, 83, 52, 84, 54, 55, 49, 0, 56]), (12, [85, 58, 59, 60, 59, 0, 86, 62, 87, 64, 65, 59, 0, 0]), (6, [66, 0, 66, 67, 66, 68, 0, 68, 0, 69, 70, 66, 66, 66])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(14677, 1706), (16213, 170), (15701, 682), (3638, 457), (2421, 1674), (3639, 136), (3639, 456), (3639, 392), (2421, 1672), (2421, 1160), (3638, 12745), (3638, 8649), (14366, 481), (14356, 2027), (14364, 481), (14876, 481), (15380, 1003), (14357, 1706), (15958, 169), (14430, 161), (14430, 417), (15893, 170), (15381, 682), (2063, 12432), (2062, 12785), (2052, 14331), (2060, 12785), (2095, 12432), (2126, 12432), (2316, 12432), (2572, 12785), (3076, 13307)]
private def lf_1 : List (Nat × Nat) := [(7718, 473), (2078, 481), (2068, 2027), (2076, 481), (7719, 472), (6191, 144), (7719, 408), (2588, 481), (3092, 1003), (6191, 8336), (11814, 4569), (6174, 481), (6164, 2027), (6172, 481), (11783, 4568), (10255, 4240), (11783, 4504), (6684, 481), (7188, 1003), (14421, 1706), (16150, 233), (14620, 225), (15957, 170), (15445, 682), (15, 2176), (14, 14833), (12, 14833), (63, 2176), (47, 2176), (78, 2176), (268, 2176), (524, 14833)]
private def lf_2 : List (Nat × Nat) := [(1028, 15355), (4143, 2176), (8207, 2176), (6190, 465), (6191, 464), (6191, 400), (10286, 4561), (10255, 4560), (10255, 4496)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 15 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 15
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 6 0 _ sub cert_0

end PEqualNP.Outside.L_lib_30365

theorem PEqualNP.Outside.L_lib_30365 : let N : List (List ℕ) := [[1, 6], [3, 9], [7, 11], [2, 7], [5, 12], [0, 1], [1, 8], [4, 5], [1, 3], [3, 10], [2, 3], [4, 7], [5, 13], [0, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30365.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
