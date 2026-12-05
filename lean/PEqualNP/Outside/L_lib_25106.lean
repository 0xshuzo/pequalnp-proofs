import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25106 :
  ∀ n m : ℕ,
    (∃ k : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → u ≠ v →
        (k u = true → k v = true → PEqualNP.UniformTemplate.adj m u v = true) ∧
        (k u = false → k v = false → PEqualNP.UniformTemplate.adj m u v = false)) →
    (∃ p : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → p u ≠ p v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → u ≠ w → PEqualNP.UniformTemplate.adj m v u = true → PEqualNP.UniformTemplate.adj m v w = true → p v < p u → p v < p w → PEqualNP.UniformTemplate.adj m u w = true) ∧
    (∃ q : ℕ → ℕ, (∀ u v : ℕ, u < n → v < n → u ≠ v → q u ≠ q v) ∧ ∀ v u w : ℕ, v < n → u < n → w < n → PEqualNP.UniformTemplate.adj m v u = false → PEqualNP.UniformTemplate.adj m v w = false → q v < q u → q v < q w → PEqualNP.UniformTemplate.adj m u w = false) := by
  intro n m hsplit
  obtain ⟨k, hk⟩ := hsplit
  have hirr : ∀ u, PEqualNP.UniformTemplate.adj m u u = false := by
    intro u
    simp [PEqualNP.UniformTemplate.adj]
  refine ⟨⟨fun u => if k u = true then n + u else u, ?_, ?_⟩,
    ⟨fun u => if k u = true then u else n + u, ?_, ?_⟩⟩
  · intro u v hu hv huv
    show (if k u = true then n + u else u) ≠ (if k v = true then n + v else v)
    split_ifs <;> omega
  · intro v u w hv hu hw huw hvu hvw hpu hpw
    have hpu' : (if k v = true then n + v else v) < (if k u = true then n + u else u) := hpu
    have hpw' : (if k v = true then n + v else v) < (if k w = true then n + w else w) := hpw
    have hvu' : v ≠ u := by
      rintro rfl
      rw [hirr] at hvu
      exact Bool.false_ne_true hvu
    have hvw' : v ≠ w := by
      rintro rfl
      rw [hirr] at hvw
      exact Bool.false_ne_true hvw
    have hku : k u = true := by
      by_contra h
      by_cases hkv : k v = true
      · rw [if_pos hkv, if_neg h] at hpu'
        omega
      · have := (hk v u hv hu hvu').2 (by simpa using hkv) (by simpa using h)
        rw [this] at hvu
        exact Bool.false_ne_true hvu
    have hkw : k w = true := by
      by_contra h
      by_cases hkv : k v = true
      · rw [if_pos hkv, if_neg h] at hpw'
        omega
      · have := (hk v w hv hw hvw').2 (by simpa using hkv) (by simpa using h)
        rw [this] at hvw
        exact Bool.false_ne_true hvw
    exact (hk u w hu hw huw).1 hku hkw
  · intro u v hu hv huv
    show (if k u = true then u else n + u) ≠ (if k v = true then v else n + v)
    split_ifs <;> omega
  · intro v u w hv hu hw hvu hvw hqu hqw
    by_cases huw : u = w
    · subst huw
      exact hirr u
    have hqu' : (if k v = true then v else n + v) < (if k u = true then u else n + u) := hqu
    have hqw' : (if k v = true then v else n + v) < (if k w = true then w else n + w) := hqw
    have hvu' : v ≠ u := by
      rintro rfl
      exact lt_irrefl _ hqu'
    have hvw' : v ≠ w := by
      rintro rfl
      exact lt_irrefl _ hqw'
    have hku : k u = false := by
      by_contra h
      have h' : k u = true := by simpa using h
      by_cases hkv : k v = true
      · have := (hk v u hv hu hvu').1 hkv h'
        rw [this] at hvu
        exact absurd hvu (by decide)
      · rw [if_neg hkv, if_pos h'] at hqu'
        omega
    have hkw : k w = false := by
      by_contra h
      have h' : k w = true := by simpa using h
      by_cases hkv : k v = true
      · have := (hk v w hv hw hvw').1 hkv h'
        rw [this] at hvw
        exact absurd hvw (by decide)
      · rw [if_neg hkv, if_pos h'] at hqw'
        omega
    exact (hk u w hu hw huw).2 hku hkw
