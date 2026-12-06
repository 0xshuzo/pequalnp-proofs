import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25564 : ∀ n m : ℕ, 1 ≤ n →
  (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
    (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
    (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) →
  (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧
    ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w →
      PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w →
      PEqualNP.UniformTemplate.adj m u w = true) ∧
  (∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
    PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false →
    PEqualNP.UniformTemplate.adj m u v = false) := by
  intro n m hn hk0
  obtain ⟨k, hk⟩ := hk0
  have hself : ∀ x, PEqualNP.UniformTemplate.adj m x x = false := by
    intro x
    simp [PEqualNP.UniformTemplate.adj]
  have hI : ∀ x y, x < n → y < n → k x = false → k y = false → PEqualNP.UniformTemplate.adj m x y = false := by
    intro x y hx hy hkx hky
    by_cases hxy : x = y
    · subst hxy
      exact hself x
    · exact (hk x y hx hy hxy).2 hkx hky
  have hK : ∀ x y, x < n → y < n → x ≠ y → k x = true → k y = true → PEqualNP.UniformTemplate.adj m x y = true :=
    fun x y hx hy hxy => (hk x y hx hy hxy).1
  refine ⟨⟨fun u => if k u = true then n + u else u, ?_, ?_⟩, ?_⟩
  · intro u v hu hv huv
    simp only
    split_ifs <;> omega
  · intro v u w hv hu hw huw hvu hvw hpu hpw
    simp only at hpu hpw
    by_cases hkv : k v = true
    · have hku : k u = true := by
        by_contra h
        simp only [hkv, h, if_true, if_false] at hpu
        omega
      have hkw : k w = true := by
        by_contra h
        simp only [hkv, h, if_true, if_false] at hpw
        omega
      exact hK u w hu hw huw hku hkw
    · have hkv' : k v = false := by simpa using hkv
      have hku : k u = true := by
        by_contra h
        have h' : k u = false := by simpa using h
        rw [hI v u hv hu hkv' h'] at hvu
        exact absurd hvu (by decide)
      have hkw : k w = true := by
        by_contra h
        have h' : k w = false := by simpa using h
        rw [hI v w hv hw hkv' h'] at hvw
        exact absurd hvw (by decide)
      exact hK u w hu hw huw hku hkw
  · by_cases hex : ∃ a, a < n ∧ k a = true
    · obtain ⟨a, ha, hka⟩ := hex
      refine ⟨a, ha, fun u v hu hv hua hva hau hav => ?_⟩
      have hku : k u = false := by
        by_contra h
        have h' : k u = true := by simpa using h
        rw [hK a u ha hu (Ne.symm hua) hka h'] at hau
        exact absurd hau (by decide)
      have hkv : k v = false := by
        by_contra h
        have h' : k v = true := by simpa using h
        rw [hK a v ha hv (Ne.symm hva) hka h'] at hav
        exact absurd hav (by decide)
      exact hI u v hu hv hku hkv
    · push_neg at hex
      refine ⟨0, hn, fun u v hu hv _ _ _ _ => hI u v hu hv ?_ ?_⟩
      · simpa using hex u hu
      · simpa using hex v hv
