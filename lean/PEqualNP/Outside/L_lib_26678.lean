import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26678

def NL : List (List ℕ) :=
  [[1, 5], [2, 5, 6], [4, 6, 7], [1, 2], [0, 6, 7], [3, 6], [2, 3, 7], [0, 1, 2, 3, 4, 6]]

def stepX (X : Finset ℕ) : Finset ℕ := X.filter (fun v => ∃ w ∈ NL.getD v [], w ∈ X)

def coreX (X : Finset ℕ) : Finset ℕ := stepX^[8] X

set_option maxRecDepth 100000 in
theorem key : ∀ t ∈ (Finset.range 8).powerset, 3 ∈ t →
    (∀ v ∈ t, ∃ w ∈ NL.getD v [], w ∈ t) → 0 ∉ coreX ((Finset.range 8) \ t) := by decide

theorem sub_core {A X : Finset ℕ} (hAX : A ⊆ X)
    (hA : ∀ v ∈ A, ∃ w ∈ NL.getD v [], w ∈ A) : A ⊆ coreX X := by
  have h : ∀ n, A ⊆ stepX^[n] X := by
    intro n
    induction n with
    | zero => simpa using hAX
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      simp only [stepX, Finset.mem_filter]
      refine ⟨ih hv, ?_⟩
      obtain ⟨w, hw, hwA⟩ := hA v hv
      exact ⟨w, hw, ih hwA⟩
  exact h 8

theorem lt_eight : ∀ v w : ℕ, w ∈ NL.getD v [] → w < 8 := by
  intro v w hw
  rcases lt_or_ge v 8 with h | h
  · interval_cases v <;> simp [NL] at hw <;> omega
  · rw [List.getD_eq_default _ _ (by simpa [NL] using h)] at hw
    simp at hw

end PEqualNP.Outside.L_lib_26678

open PEqualNP.Outside.L_lib_26678

theorem PEqualNP.Outside.L_lib_26678 : (let N : List (List ℕ) := [[1, 5], [2, 5, 6], [4, 6, 7], [1, 2], [0, 6, 7], [3, 6], [2, 3, 7], [0, 1, 2, 3, 4, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  classical
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  replace hstep : ∀ i : ℕ,
      (p (i + 1) ∈ NL.getD (p i) [] ∧ q (i + 1) ∈ NL.getD (q i) []) := hstep
  set A : Finset ℕ := (Finset.range 8).filter (fun v => ∃ i, p i = v) with hAdef
  set T : Finset ℕ := (Finset.range 8).filter (fun v => ∃ j, q j = v) with hTdef
  have hmemA : ∀ i, p i ∈ A := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simp only [hAdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨by simp [hp0], 0, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_eight _ _ (hstep k).1), ⟨k + 1, rfl⟩⟩
  have hmemT : ∀ j, q j ∈ T := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp only [hTdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨by simp [hq0], 0, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_eight _ _ (hstep k).2), ⟨k + 1, rfl⟩⟩
  have hsusA : ∀ v ∈ A, ∃ w ∈ NL.getD v [], w ∈ A := by
    intro v hv
    obtain ⟨-, i, rfl⟩ := Finset.mem_filter.1 hv
    exact ⟨p (i + 1), (hstep i).1, hmemA (i + 1)⟩
  have hsusT : ∀ v ∈ T, ∃ w ∈ NL.getD v [], w ∈ T := by
    intro v hv
    obtain ⟨-, j, rfl⟩ := Finset.mem_filter.1 hv
    exact ⟨q (j + 1), (hstep j).2, hmemT (j + 1)⟩
  have hsub : A ⊆ (Finset.range 8) \ T := by
    intro v hv
    obtain ⟨hv8, i, rfl⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_sdiff.2 ⟨hv8, fun hvT => ?_⟩
    obtain ⟨-, j, hj⟩ := Finset.mem_filter.1 hvT
    exact hdisj i j hj.symm
  have h0 : (0 : ℕ) ∈ coreX ((Finset.range 8) \ T) :=
    sub_core hsub hsusA (by simpa [hp0] using hmemA 0)
  exact key T (Finset.mem_powerset.2 (Finset.filter_subset _ _)) (by simpa [hq0] using hmemT 0)
    hsusT h0
