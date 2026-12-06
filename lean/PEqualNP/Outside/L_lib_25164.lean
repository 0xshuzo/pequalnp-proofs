import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25164

lemma setDig_mod_and_div {n s a v : ℕ} (hn : 1 ≤ n) (hv : v < n) :
    let s' := PEqualNP.UniformTemplate.setDig n s (a + 1) v
    s' % n ^ a = s % n ^ a ∧
    (s' / n ^ a) % n = v ∧
    s' / n ^ (a + 1) = s / n ^ (a + 1) := by
  intro s'
  have hn0 : 0 < n := by omega
  have hpow0 : 0 < n ^ a := Nat.pow_pos hn0
  have hdig : PEqualNP.UniformTemplate.dig n s (a + 1) = (s / n ^ a) % n := by
    simp [PEqualNP.UniformTemplate.dig]
  have hs_decomp : s = (s / n ^ (a + 1)) * n ^ (a + 1) + ((s / n ^ a) % n) * n ^ a + s % n ^ a := by
    have h1 := (Nat.div_add_mod s (n ^ a)).symm
    have h2 := (Nat.div_add_mod (s / n ^ a) n).symm
    have h3 : s / n ^ a / n = s / n ^ (a + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [h3] at h2
    calc s = n ^ a * (s / n ^ a) + s % n ^ a := h1
      _ = n ^ a * (n * (s / n ^ (a + 1)) + (s / n ^ a) % n) + s % n ^ a := by rw [← h2]
      _ = (s / n ^ (a + 1)) * n ^ (a + 1) + ((s / n ^ a) % n) * n ^ a + s % n ^ a := by
        rw [pow_succ]; ring
  have hs'_eq : s' = (s / n ^ (a + 1)) * n ^ (a + 1) + v * n ^ a + s % n ^ a := by
    change s - PEqualNP.UniformTemplate.dig n s (a + 1) * n ^ a + v * n ^ a = _
    rw [hdig]
    have hsub : s - (s / n ^ a % n) * n ^ a = (s / n ^ (a + 1)) * n ^ (a + 1) + s % n ^ a := by
      conv_lhs => arg 1; rw [hs_decomp]
      rw [add_right_comm, Nat.add_sub_cancel]
    omega
  have hmod_lt : s % n ^ a < n ^ a := Nat.mod_lt s hpow0
  have h1 : s' % n ^ a = s % n ^ a := by
    rw [hs'_eq]
    have : (s / n ^ (a + 1)) * n ^ (a + 1) + v * n ^ a + s % n ^ a =
        s % n ^ a + n ^ a * ((s / n ^ (a + 1)) * n + v) := by rw [pow_succ]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
  have h2 : s' / n ^ a = (s / n ^ (a + 1)) * n + v := by
    rw [hs'_eq]
    have : (s / n ^ (a + 1)) * n ^ (a + 1) + v * n ^ a + s % n ^ a =
        s % n ^ a + n ^ a * ((s / n ^ (a + 1)) * n + v) := by rw [pow_succ]; ring
    rw [this, Nat.add_mul_div_left _ _ hpow0, Nat.div_eq_of_lt hmod_lt, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  · have : s' / n ^ (a + 1) = (s' / n ^ a) / n := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [this, h2, mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hv, add_zero]

end PEqualNP.Outside.L_lib_25164

open PEqualNP.Outside.L_lib_25164

theorem PEqualNP.Outside.L_lib_25164 :
    ∀ (r n n' : ℕ) (Z : ℕ → ℕ → Prop), 1 ≤ n →
      (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n' ^ r) →
      (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n' ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n' t a w)) →
      (∃ s t : ℕ, Z s t) →
      ∀ s : ℕ, s < n ^ r → ∃ t : ℕ, Z s t := by
  intro r n n' Z hn hbound hforth hne s hs
  rcases hne with ⟨s0, t0, hZ0⟩
  have hstep : ∀ k : ℕ, k ≤ r → ∃ sk tk : ℕ, Z sk tk ∧ sk % n ^ k = s % n ^ k := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨s0, t0, hZ0, by simp [Nat.mod_one]⟩
    | succ m ih =>
      obtain ⟨sm, tm, hZm, hmod⟩ := ih (Nat.le_of_succ_le hk)
      set v := (s / n ^ m) % n
      have hv : v < n := Nat.mod_lt _ (by omega)
      obtain ⟨w, _, hZ'⟩ := hforth sm tm hZm (m + 1) v (by omega) hk hv
      refine ⟨PEqualNP.UniformTemplate.setDig n sm (m + 1) v, PEqualNP.UniformTemplate.setDig n' tm (m + 1) w, hZ', ?_⟩
      obtain ⟨hm1, hm2, _⟩ := setDig_mod_and_div (s := sm) (a := m) hn hv
      have h1 : PEqualNP.UniformTemplate.setDig n sm (m + 1) v % n ^ m = s % n ^ m := hm1.trans hmod
      have hpow_pos : 0 < n ^ m := Nat.pow_pos (by omega)
      have hdiv_mod : ∀ x : ℕ, x % n ^ (m + 1) = (x / n ^ m % n) * n ^ m + x % n ^ m := by
        intro x
        rw [pow_succ, Nat.mod_mul]
        ring
      rw [hdiv_mod, hdiv_mod, hm2, h1]
  obtain ⟨sr, tr, hZr, hmodr⟩ := hstep r le_rfl
  have hsr_lt : sr < n ^ r := (hbound sr tr hZr).1
  rw [Nat.mod_eq_of_lt hsr_lt, Nat.mod_eq_of_lt hs] at hmodr
  subst hmodr
  exact ⟨tr, hZr⟩
