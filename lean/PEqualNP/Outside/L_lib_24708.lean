import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24708_aux

open PEqualNP.UniformTemplate

theorem tri_succ (j : ℕ) : (j + 2) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1) := by
  have h : (j + 2) * (j + 1) = (j + 1) * j + (j + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem idx_lt (n lo hi : ℕ) (hlo : lo < hi) (hhi : hi < n) :
    hi * (hi - 1) / 2 + lo < n * (n - 1) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, hi = j + 1 := ⟨hi - 1, by omega⟩
  have h1 : (j + 1) * (j + 1 - 1) / 2 + lo < (j + 2) * (j + 1) / 2 := by
    rw [tri_succ, Nat.add_sub_cancel]
    omega
  have h2 : (j + 2) * (j + 1) / 2 ≤ n * (n - 1) / 2 := by
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul <;> omega
  omega

theorem adj_symm' (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

theorem adj_self' (m u : ℕ) : adj m u u = false := by
  simp [adj]

theorem adj_mod (n m u v : ℕ) (hu : u < n) (hv : v < n) :
    adj (m % 2 ^ (n * (n - 1) / 2)) u v = adj m u v := by
  by_cases h : u = v
  · subst h
    rw [adj_self', adj_self']
  · have hl : pairIdx u v < n * (n - 1) / 2 := by
      show max u v * (max u v - 1) / 2 + min u v < n * (n - 1) / 2
      apply idx_lt n
      · omega
      · omega
    unfold adj
    rw [Nat.testBit_mod_two_pow]
    simp [hl]

end PEqualNP.Outside.L_lib_24708_aux

theorem PEqualNP.Outside.L_lib_24708 :
∀ (n m u v : ℕ),
  PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m v u ∧
  PEqualNP.UniformTemplate.adj m u u = false ∧
  (u < n → v < n → PEqualNP.UniformTemplate.adj (m % 2 ^ (n * (n - 1) / 2)) u v = PEqualNP.UniformTemplate.adj m u v) := by
  intro n m u v
  exact ⟨PEqualNP.Outside.L_lib_24708_aux.adj_symm' m u v,
    PEqualNP.Outside.L_lib_24708_aux.adj_self' m u,
    fun hu hv => PEqualNP.Outside.L_lib_24708_aux.adj_mod n m u v hu hv⟩
