import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24659 : (
  ∀ n m a : ℕ, 1 ≤ n → a < n →
    (∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
      PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false → PEqualNP.UniformTemplate.adj m u v = false) →
    (PEqualNP.UniformTemplate.threeCol n m = true ↔
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m a u = true → PEqualNP.UniformTemplate.adj m a v = true → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v)
  ) := by
  intro n m a hn ha hP
  have enc : ∀ n : ℕ, ∀ f : ℕ → ℕ, (∀ i, f i < 3) → ∃ c, c < 3 ^ n ∧ ∀ u < n, (c / 3 ^ u) % 3 = f u := by
    intro n
    induction n with
    | zero => intro f hf; exact ⟨0, by simp, by intro u hu; omega⟩
    | succ n ih =>
      intro f hf
      obtain ⟨c, hc, h⟩ := ih (fun i => f (i + 1)) (fun i => hf _)
      refine ⟨f 0 + 3 * c, ?_, ?_⟩
      · have := hf 0
        rw [pow_succ]
        omega
      · intro u hu
        cases u with
        | zero => have := hf 0; simp; omega
        | succ u =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have h3 : (f 0 + 3 * c) / 3 = c := by have := hf 0; omega
          rw [h3]
          exact h u (by omega)
  have adjne : ∀ u v, PEqualNP.UniformTemplate.adj m u v = true → u ≠ v := by
    intro u v h
    unfold PEqualNP.UniformTemplate.adj at h
    intro e
    subst e
    simp at h
  constructor
  · intro h
    unfold PEqualNP.UniformTemplate.threeCol at h
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨c, hc, hall⟩ := h
    have key : ∀ u v, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true →
        PEqualNP.UniformTemplate.dig 3 c (u + 1) ≠ PEqualNP.UniformTemplate.dig 3 c (v + 1) := by
      intro u v hu hv huv e
      have := hall u hu v hv
      simp [huv, e] at this
    refine ⟨fun u => decide (PEqualNP.UniformTemplate.dig 3 c (u + 1) = (PEqualNP.UniformTemplate.dig 3 c (a + 1) + 1) % 3), ?_⟩
    intro u v hu hv hau hav huv
    have h1 := key a u ha hu hau
    have h2 := key a v ha hv hav
    have h3 := key u v hu hv huv
    have l1 : PEqualNP.UniformTemplate.dig 3 c (u + 1) < 3 := by
      unfold PEqualNP.UniformTemplate.dig; exact Nat.mod_lt _ (by norm_num)
    have l2 : PEqualNP.UniformTemplate.dig 3 c (v + 1) < 3 := by
      unfold PEqualNP.UniformTemplate.dig; exact Nat.mod_lt _ (by norm_num)
    have l3 : PEqualNP.UniformTemplate.dig 3 c (a + 1) < 3 := by
      unfold PEqualNP.UniformTemplate.dig; exact Nat.mod_lt _ (by norm_num)
    simp only [ne_eq, decide_eq_decide]
    omega
  · rintro ⟨cc, hcc⟩
    let f : ℕ → ℕ := fun u => if u = a then 0 else if PEqualNP.UniformTemplate.adj m a u = true then (if cc u = true then 1 else 2) else 0
    obtain ⟨c, hc, hd⟩ := enc n f (by intro i; simp only [f]; split_ifs <;> omega)
    unfold PEqualNP.UniformTemplate.threeCol
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨c, hc, ?_⟩
    intro u hu v hv
    have hdu : PEqualNP.UniformTemplate.dig 3 c (u + 1) = f u := by
      simpa [PEqualNP.UniformTemplate.dig] using hd u hu
    have hdv : PEqualNP.UniformTemplate.dig 3 c (v + 1) = f v := by
      simpa [PEqualNP.UniformTemplate.dig] using hd v hv
    by_contra hcon
    have hcon' : PEqualNP.UniformTemplate.adj m u v = true ∧ PEqualNP.UniformTemplate.dig 3 c (u + 1) = PEqualNP.UniformTemplate.dig 3 c (v + 1) := by
      simpa using hcon
    obtain ⟨huv, heq⟩ := hcon'
    rw [hdu, hdv] at heq
    have hne := adjne u v huv
    by_cases hu' : u = a
    · subst hu'
      simp only [f, ite_true, if_neg (Ne.symm hne), if_pos huv] at heq
      split_ifs at heq <;> omega
    · by_cases hv' : v = a
      · subst hv'
        have hvu : PEqualNP.UniformTemplate.adj m v u = true := by
          unfold PEqualNP.UniformTemplate.adj PEqualNP.UniformTemplate.pairIdx at huv ⊢
          rw [min_comm v u, max_comm v u]
          simpa [Ne.symm hne, hne] using huv
        simp only [f, ite_true, if_neg hne, if_pos hvu] at heq
        split_ifs at heq <;> omega
      · by_cases hau : PEqualNP.UniformTemplate.adj m a u = true
        · by_cases hav : PEqualNP.UniformTemplate.adj m a v = true
          · have := hcc u v hu hv hau hav huv
            simp only [f] at heq
            rw [if_neg hu', if_pos hau, if_neg hv', if_pos hav] at heq
            revert heq this
            cases cc u <;> cases cc v <;> simp
          · simp only [f] at heq
            rw [if_neg hu', if_pos hau, if_neg hv', if_neg hav] at heq
            split_ifs at heq <;> omega
        · by_cases hav : PEqualNP.UniformTemplate.adj m a v = true
          · simp only [f] at heq
            rw [if_neg hu', if_neg hau, if_neg hv', if_pos hav] at heq
            split_ifs at heq <;> omega
          · have := hP u v hu hv hu' hv' (by simpa using hau) (by simpa using hav)
            rw [huv] at this
            exact absurd this (by simp)
