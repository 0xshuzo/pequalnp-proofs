import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24993_aux

open PEqualNP.UniformTemplate

lemma adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm, max_comm, bne_comm]

lemma adj_self (m u : ℕ) : adj m u u = false := by
  simp [adj]

lemma dig_succ (c u : ℕ) : dig 3 c (u + 1) = c / 3 ^ u % 3 := by
  simp [dig]

lemma threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ c, c < 3 ^ n ∧ ∀ u, u < n → ∀ v, v < n → adj m u v = true → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
  unfold threeCol
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun u hu v hv huv => ?_⟩
    rcases h u hu v hv with h1 | h1
    · simp [huv] at h1
    · exact h1
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun u hu v hv => ?_⟩
    by_cases huv : adj m u v = true
    · exact Or.inr (h u hu v hv huv)
    · left; simpa using huv

lemma dig_mod (c n u : ℕ) (hu : u < n) : (c % 3 ^ n) / 3 ^ u % 3 = c / 3 ^ u % 3 := by
  have h1 : 3 ^ n = 3 ^ u * 3 ^ (n - u) := by rw [← pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 3 (by omega)

lemma dig_add (c k n u : ℕ) (hu : u < n) : (c + k * 3 ^ n) / 3 ^ u % 3 = c / 3 ^ u % 3 := by
  have h1 : k * 3 ^ n = (k * 3 ^ (n - u)) * 3 ^ u := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
  have h2 : 3 ∣ k * 3 ^ (n - u) := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) k
  obtain ⟨q, hq⟩ := h2
  rw [hq, Nat.add_mul_mod_self_left]

lemma dig_top (c k n : ℕ) (hc : c < 3 ^ n) (hk : k < 3) : (c + k * 3 ^ n) / 3 ^ n % 3 = k := by
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add, Nat.mod_eq_of_lt hk]

lemma lt_top (c k n : ℕ) (hc : c < 3 ^ n) (hk : k < 3) : c + k * 3 ^ n < 3 ^ (n + 1) := by
  rw [pow_succ]
  interval_cases k <;> omega

end PEqualNP.Outside.L_lib_24993_aux

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24993_aux in
theorem PEqualNP.Outside.L_lib_24993 : (∀ (n m : ℕ),
  (∃ a b : ℕ, ∀ u : ℕ, u < n → PEqualNP.UniformTemplate.adj m n u = true → u = a ∨ u = b) →
  PEqualNP.UniformTemplate.threeCol (n + 1) m = PEqualNP.UniformTemplate.threeCol n m) := by
  intro n m ⟨a, b, hab⟩
  apply Bool.eq_iff_iff.mpr
  rw [threeCol_iff, threeCol_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c % 3 ^ n, Nat.mod_lt _ (by positivity), fun u hu v hv huv => ?_⟩
    rw [dig_succ, dig_succ, dig_mod c n u hu, dig_mod c n v hv, ← dig_succ, ← dig_succ]
    exact h u (by omega) v (by omega) huv
  · rintro ⟨c, hc, h⟩
    set da := dig 3 c (a + 1) with hda
    set db := dig 3 c (b + 1) with hdb
    have hda3 : da < 3 := by rw [hda, dig_succ]; exact Nat.mod_lt _ (by norm_num)
    have hdb3 : db < 3 := by rw [hdb, dig_succ]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨k, hk3, hka, hkb⟩ : ∃ k, k < 3 ∧ k ≠ da ∧ k ≠ db := by
      by_cases h0 : 0 ≠ da ∧ 0 ≠ db
      · exact ⟨0, by norm_num, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ da ∧ 1 ≠ db
        · exact ⟨1, by norm_num, h1.1, h1.2⟩
        · exact ⟨2, by norm_num, by omega, by omega⟩
    refine ⟨c + k * 3 ^ n, lt_top c k n hc hk3, fun u hu v hv huv => ?_⟩
    have low : ∀ w, w < n → dig 3 (c + k * 3 ^ n) (w + 1) = dig 3 c (w + 1) := by
      intro w hw; rw [dig_succ, dig_succ, dig_add c k n w hw]
    have top : dig 3 (c + k * 3 ^ n) (n + 1) = k := by rw [dig_succ, dig_top c k n hc hk3]
    have hn : ∀ w, w < n → adj m n w = true → dig 3 c (w + 1) ≠ k := by
      intro w hw hadj
      rcases hab w hw hadj with rfl | rfl
      · exact fun e => hka (by rw [hda]; exact e.symm)
      · exact fun e => hkb (by rw [hdb]; exact e.symm)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | rfl
    · rw [low u hu', low v hv']; exact h u hu' v hv' huv
    · rw [low u hu', top]; exact hn u hu' (by rw [adj_symm]; exact huv)
    · rw [top, low v hv']; exact fun e => hn v hv' huv e.symm
    · simp [adj_self] at huv
