import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24992_aux

open PEqualNP.UniformTemplate

theorem tri_step (a : ℕ) : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
  have h : (a + 1) * a = a * (a - 1) + 2 * a := by
    cases a with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
  rw [h, Nat.add_mul_div_left _ _ (by decide)]

theorem pairIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    pairIdx u v < n * (n - 1) / 2 := by
  unfold pairIdx
  have hlt : min u v < max u v := by omega
  have hmax : max u v + 1 ≤ n := by omega
  have h1 : max u v * (max u v - 1) / 2 + min u v < max u v * (max u v - 1) / 2 + max u v := by
    omega
  rw [tri_step] at h1
  have h2 : (max u v + 1) * max u v ≤ n * (n - 1) := by
    have hsub : max u v ≤ n - 1 := by omega
    exact Nat.mul_le_mul hmax hsub
  exact Nat.lt_of_lt_of_le h1 (Nat.div_le_div_right h2)

theorem full_adj (n u v : ℕ) (hu : u < n) (hv : v < n) :
    adj (2 ^ (n * (n - 1) / 2) - 1) u v = decide (u ≠ v) := by
  unfold adj
  by_cases h : u = v
  · subst h
    simp
  · have hlt := pairIdx_lt hu hv h
    have htb : (2 ^ (n * (n - 1) / 2) - 1).testBit (pairIdx u v) = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt
    simp [h, htb]

theorem dig3_lt (c a : ℕ) : dig 3 c a < 3 := by
  unfold dig
  exact Nat.mod_lt _ (by decide)

theorem full_threeCol (n : ℕ) :
    threeCol n (2 ^ (n * (n - 1) / 2) - 1) = decide (n ≤ 3) := by
  rcases n with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · have hdec : decide (k + 4 ≤ 3) = false := by
      apply decide_eq_false
      omega
    rw [hdec]
    apply Bool.eq_false_iff.mpr
    intro htrue
    unfold threeCol at htrue
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne] at htrue
    obtain ⟨c, _, hc⟩ := htrue
    have hneq : ∀ u v : ℕ, u < 4 → v < 4 → u ≠ v → dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
      intro u v hu hv huv
      have h1 := hc u (by omega) v (by omega)
      have ha := full_adj (k + 4) u v (by omega) (by omega)
      have hat : adj (2 ^ ((k + 4) * (k + 4 - 1) / 2) - 1) u v = true := by
        rw [ha]
        exact decide_eq_true huv
      rcases h1 with hfalse | hne
      · rw [hat] at hfalse
        cases hfalse
      · exact hne
    have h01 := hneq 0 1 (by omega) (by omega) (by omega)
    have h02 := hneq 0 2 (by omega) (by omega) (by omega)
    have h03 := hneq 0 3 (by omega) (by omega) (by omega)
    have h12 := hneq 1 2 (by omega) (by omega) (by omega)
    have h13 := hneq 1 3 (by omega) (by omega) (by omega)
    have h23 := hneq 2 3 (by omega) (by omega) (by omega)
    have d0 := dig3_lt c (0 + 1)
    have d1 := dig3_lt c (1 + 1)
    have d2 := dig3_lt c (2 + 1)
    have d3 := dig3_lt c (3 + 1)
    omega

end PEqualNP.Outside.L_lib_24992_aux

theorem PEqualNP.Outside.L_lib_24992 : (
  ∀ (n : ℕ),
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj (2 ^ (n * (n - 1) / 2) - 1) u v = decide (u ≠ v)) ∧
    PEqualNP.UniformTemplate.threeCol n (2 ^ (n * (n - 1) / 2) - 1) = decide (n ≤ 3)
  ) := by
  intro n
  exact ⟨PEqualNP.Outside.L_lib_24992_aux.full_adj n, PEqualNP.Outside.L_lib_24992_aux.full_threeCol n⟩
