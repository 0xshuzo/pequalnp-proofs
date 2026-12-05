import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24888_aux
open PEqualNP.UniformTemplate

private theorem testBit_foldl_maskOf (p : Nat → Bool) :
    ∀ (k acc t : Nat),
      ((List.range k).foldl (fun a i => if p i then a ||| (1 <<< i) else a) acc).testBit t =
        if t < k then (acc.testBit t || p t) else acc.testBit t := by
  intro k
  induction k with
  | zero =>
    intro acc t
    simp
  | succ k ih =>
    intro acc t
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep := ih acc t
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte]
      rw [Nat.testBit_or, hstep, Nat.testBit_shiftLeft]
      by_cases htk : t < k
      · have hlt : t < k + 1 := Nat.lt_succ_of_lt htk
        have hnotge : ¬ (k ≤ t) := Nat.not_le.mpr htk
        simp [htk, hlt, hnotge]
      · by_cases heq : t = k
        · subst heq
          have hlt : t < t + 1 := Nat.lt_succ_self t
          have hnot : ¬ (t < t) := Nat.lt_irrefl t
          simp [hlt, hpk]
        · have hnotlt : ¬ (t < k + 1) := by omega
          have hgt : k < t := by omega
          have hsub : t - k ≠ 0 := by omega
          have h1 : (1 : Nat).testBit (t - k) = false := by
            rcases Nat.exists_eq_succ_of_ne_zero hsub with ⟨d, hd⟩
            rw [hd]
            simp [Nat.testBit_succ]
          simp [htk, hnotlt, h1]
    · have hpkf : p k = false := Bool.eq_false_iff.mpr hpk
      simp only [hpkf, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      by_cases htk : t < k
      · have hlt : t < k + 1 := Nat.lt_succ_of_lt htk
        simp [htk, hlt]
      · by_cases heq : t = k
        · subst heq
          have hlt : t < t + 1 := Nat.lt_succ_self t
          have hnot : ¬ (t < t) := Nat.lt_irrefl t
          simp [hlt, hpkf]
        · have hnotlt : ¬ (t < k + 1) := by omega
          simp [htk, hnotlt]

private theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) (ht : t < N) :
    (maskOf N p).testBit t = p t := by
  unfold maskOf
  rw [testBit_foldl_maskOf]
  simp [ht]

private theorem setDig_one_eq (n t v : Nat) :
    setDig n t 1 v = (t / n) * n + v := by
  unfold setDig dig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have hdiv : (t / n) * n + t % n = t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t n
  omega

private theorem setDig_one_lt (n t v : Nat) (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 1 v < n ^ 2 := by
  rw [setDig_one_eq]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hsq : n ^ 2 = n * n := Nat.pow_two n
  rw [hsq] at ht ⊢
  have hq : t / n < n := (Nat.div_lt_iff_lt_mul hn).mpr ht
  have h1 : (t / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hq
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem dig_one_setDig_one (n t v : Nat) (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  rw [setDig_one_eq]
  unfold dig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  rw [Nat.mul_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hv

private theorem dig_two_setDig_one (n t v : Nat) (hv : v < n) :
    dig n (setDig n t 1 v) 2 = dig n t 2 := by
  rw [setDig_one_eq]
  unfold dig
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  have hdiv : ((t / n) * n + v) / n = t / n := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
  simp [hdiv]

theorem main :
    ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
      let T : List Rule := [Rule.prev 1, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3]
      let c : List ℕ := round n 2 m T prv
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (getRel prv 1) t = true ↔ p (dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (getRel c 4) t = true ↔ p (dig n t 2) = true) := by
  intro n m prv p hn
  dsimp only
  intro hprv t ht
  have hn0 : 0 < n := hn
  have hget4 : getRel (UniformTemplate.round n 2 m [Rule.prev 1, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3] prv) 4 =
      maskOf (n ^ 2) (fun u => (List.range n).any fun v =>
        Nat.testBit (getRel prv 1 &&& maskOf (n ^ 2) (fun s => dig n s 1 == dig n s 2))
          (setDig n u 1 v)) := rfl
  rw [hget4, testBit_maskOf (n ^ 2) _ t ht, List.any_eq_true]
  constructor
  · rintro ⟨v, hv_mem, hv_bit⟩
    have hv : v < n := List.mem_range.mp hv_mem
    have hlt : setDig n t 1 v < n ^ 2 := setDig_one_lt n t v ht hv
    rw [Nat.testBit_and, Bool.and_eq_true] at hv_bit
    rcases hv_bit with ⟨h1, h2⟩
    rw [hprv (setDig n t 1 v) hlt, dig_one_setDig_one n t v hv] at h1
    rw [testBit_maskOf (n ^ 2) _ (setDig n t 1 v) hlt, beq_iff_eq,
        dig_one_setDig_one n t v hv, dig_two_setDig_one n t v hv] at h2
    rw [← h2]
    exact h1
  · intro hp
    refine ⟨dig n t 2, List.mem_range.mpr ?_, ?_⟩
    · unfold dig
      exact Nat.mod_lt _ hn0
    · have hv : dig n t 2 < n := by
        unfold dig
        exact Nat.mod_lt _ hn0
      have hlt : setDig n t 1 (dig n t 2) < n ^ 2 := setDig_one_lt n t (dig n t 2) ht hv
      rw [Nat.testBit_and, Bool.and_eq_true]
      constructor
      · rw [hprv (setDig n t 1 (dig n t 2)) hlt, dig_one_setDig_one n t (dig n t 2) hv]
        exact hp
      · rw [testBit_maskOf (n ^ 2) _ (setDig n t 1 (dig n t 2)) hlt, beq_iff_eq,
            dig_one_setDig_one n t (dig n t 2) hv, dig_two_setDig_one n t (dig n t 2) hv]

end PEqualNP.Outside.L_lib_24888_aux

theorem PEqualNP.Outside.L_lib_24888 : (
  ∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3]
    let c : List ℕ := PEqualNP.UniformTemplate.round n 2 m T prv
    (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel c 4) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 2) = true)
  ) :=
  PEqualNP.Outside.L_lib_24888_aux.main
