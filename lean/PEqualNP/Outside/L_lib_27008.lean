import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27008

def NN : List (List ℕ) := [[1, 6], [2, 6], [4, 7], [1, 2, 4, 5], [5, 8], [0, 9], [3, 7], [3, 8], [3, 9], [0, 3, 6, 7]]

def Cl (S : Finset ℕ) : Bool := (List.range 10).all (fun v => !decide (v ∈ S) || (NN.getD v []).any (fun w => decide (w ∈ S)))

lemma key : ∀ S ∈ (Finset.range 10).powerset, Cl S = true → 0 ∈ S →
    ∀ T ∈ ((Finset.range 10) \ S).powerset, Cl T = true → 3 ∉ T := by decide +kernel

end PEqualNP.Outside.L_lib_27008

open PEqualNP.Outside.L_lib_27008 in
theorem PEqualNP.Outside.L_lib_27008 : (
  let N : List (List ℕ) := [[1, 6], [2, 6], [4, 7], [1, 2, 4, 5], [5, 8], [0, 9], [3, 7], [3, 8], [3, 9], [0, 3, 6, 7]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  classical
  have hlt : ∀ (r : ℕ → ℕ), r 0 < 10 → (∀ i, r (i+1) ∈ N.getD (r i) []) → ∀ i, r i < 10 := by
    intro r h0 hs i
    have key2 : ∀ x y, x < 10 → y ∈ N.getD x [] → y < 10 := by
      intro x y hx hy
      interval_cases x <;> simp [N] at hy <;> omega
    induction i with
    | zero => exact h0
    | succ n ih => exact key2 _ _ ih (hs n)
  have hpl := hlt p (by omega) (fun i => (hstep i).1)
  have hql := hlt q (by omega) (fun i => (hstep i).2)
  have cl : ∀ (r : ℕ → ℕ), (∀ i, r i < 10) → (∀ i, r (i+1) ∈ N.getD (r i) []) →
      Cl ((Finset.range 10).filter (fun v => ∃ i, r i = v)) = true := by
    intro r hl hs
    unfold Cl
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    intro v hv
    by_cases h : v < 10 ∧ ∃ i, r i = v
    · right
      obtain ⟨_, i, rfl⟩ := h
      exact ⟨r (i+1), hs i, hl _, i+1, rfl⟩
    · left; exact h
  refine key _ ?_ (cl p hpl fun i => (hstep i).1) ?_ _ ?_ (cl q hql fun i => (hstep i).2) ?_
  · simp [Finset.mem_powerset, Finset.filter_subset]
  · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, 0, hp0⟩
  · rw [Finset.mem_powerset]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at hv ⊢
    obtain ⟨h, j, rfl⟩ := hv
    exact ⟨h, fun ⟨_, i, hi⟩ => hdis i j hi⟩
  · simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, 0, hq0⟩
