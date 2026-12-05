import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25004_aux

private lemma testBit_maskOf_step (acc : ℕ) (p : ℕ → Bool) (k t : ℕ) :
    (if p k then acc ||| (1 <<< k) else acc).testBit t =
      (acc.testBit t || (decide (t = k) && p k)) := by
  by_cases hpk : p k = true
  · simp only [hpk, ↓reduceIte, Bool.and_true, Nat.testBit_lor, Nat.testBit_shiftLeft]
    by_cases htk : t = k
    · subst htk; simp
    · by_cases hlt : t < k
      · simp [htk, Nat.not_le_of_lt hlt]
      · have hgt : t - k ≠ 0 := by omega
        simp [htk, Nat.le_of_not_lt hlt, Nat.testBit_one_eq_true_iff_self_eq_zero, hgt]
  · have hpf : p k = false := Bool.eq_false_iff.mpr hpk
    simp [hpf]

private lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (PEqualNP.UniformTemplate.maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold PEqualNP.UniformTemplate.maskOf
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, testBit_maskOf_step, ih]
    by_cases hlt : t < k
    · have hne : t ≠ k := by omega
      have hlt' : t < k + 1 := by omega
      simp [hlt, hne, hlt']
    · by_cases heq : t = k
      · subst heq; simp
      · have hge : ¬ t < k + 1 := by omega
        simp [hlt, heq, hge]

private lemma setDig_decomp (n t a v : ℕ) (hn : 0 < n) :
    PEqualNP.UniformTemplate.setDig n t a v =
      (t / (n ^ (a - 1) * n)) * (n ^ (a - 1) * n) + v * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set P := n ^ (a - 1)
  have h1 : t = (t / P) * P + t % P := by
    have := Nat.div_add_mod t P
    rw [Nat.mul_comm] at this
    omega
  have h2 : t / P = ((t / P) / n) * n + (t / P) % n := by
    have := Nat.div_add_mod (t / P) n
    rw [Nat.mul_comm] at this
    omega
  have h3 : (t / P) / n = t / (P * n) := Nat.div_div_eq_div_mul t P n
  rw [h3] at h2
  have h4 : t = (t / (P * n)) * (P * n) + ((t / P) % n) * P + t % P := by
    nlinarith
  omega

private lemma setDig_lt {n r t a v : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r) (ht : t < n ^ r) (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n t a v < n ^ r := by
  have hn : 0 < n := by omega
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  have hP : 0 < P := Nat.pow_pos hn
  have hnr : n ^ r = (P * n) * n ^ (r - a) := by
    have : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    exact this
  have hq : t / (P * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hn)]
    rw [Nat.mul_comm] at hnr
    omega
  have hmod : t % P < P := Nat.mod_lt t hP
  have hvP : v * P + t % P < P * n := by
    have : (v + 1) * P ≤ n * P := Nat.mul_le_mul_right P hv
    nlinarith
  have htot : (t / (P * n) + 1) * (P * n) ≤ n ^ r := by
    rw [hnr, Nat.mul_comm (P * n)]
    exact Nat.mul_le_mul_right (P * n) hq
  nlinarith

private lemma dig_setDig_self {n t a v : ℕ} (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) a = v := by
  have hn : 0 < n := by omega
  unfold PEqualNP.UniformTemplate.dig
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  have hP : 0 < P := Nat.pow_pos hn
  have hdiv : ((t / (P * n)) * (P * n) + v * P + t % P) / P = (t / (P * n)) * n + v := by
    have hrew : (t / (P * n)) * (P * n) + v * P + t % P = t % P + ((t / (P * n)) * n + v) * P := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt t hP), Nat.zero_add]
  rw [hdiv, Nat.mul_add_mod_of_lt hv]

private lemma setDig_setDig_self {n t a v v' : ℕ} (hv : v < n) :
    PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t a v) a v' =
      PEqualNP.UniformTemplate.setDig n t a v' := by
  have hdg := dig_setDig_self (n := n) (t := t) (a := a) hv
  have h1 : PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t a v) a v' =
      PEqualNP.UniformTemplate.setDig n t a v - PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) a * n ^ (a - 1) + v' * n ^ (a - 1) := rfl
  rw [h1, hdg]
  unfold PEqualNP.UniformTemplate.setDig
  have hd : PEqualNP.UniformTemplate.dig n t a * n ^ (a - 1) ≤ t := by
    unfold PEqualNP.UniformTemplate.dig
    have h1 : (t / n ^ (a - 1)) % n ≤ t / n ^ (a - 1) := Nat.mod_le _ _
    have h2 := Nat.mul_le_mul_right (n ^ (a - 1)) h1
    have h3 : (t / n ^ (a - 1)) * n ^ (a - 1) ≤ t := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le t _
    omega
  omega

end PEqualNP.Outside.L_lib_25004_aux

theorem PEqualNP.Outside.L_lib_25004 : ∀ (n r m a w : ℕ) (prv : List ℕ), 1 ≤ a → a ≤ r →
  let e : ℕ := PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex a 1);
  ∀ t v : ℕ, t < n ^ r → v < n → Nat.testBit e (PEqualNP.UniformTemplate.setDig n t a v) = Nat.testBit e t := by
  intro n r m a w prv ha1 har
  dsimp only
  intro t v ht hv
  simp only [PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel,
    List.getD_eq_getElem?_getD, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    PEqualNP.Outside.L_lib_25004_aux.testBit_maskOf]
  have hlt := PEqualNP.Outside.L_lib_25004_aux.setDig_lt ha1 har ht hv
  simp only [ht, hlt, decide_true, Bool.true_and]
  congr 1
  funext v'
  rw [PEqualNP.Outside.L_lib_25004_aux.setDig_setDig_self hv]
