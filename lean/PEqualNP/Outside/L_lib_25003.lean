import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25003_aux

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

private lemma dig_setDig_lt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b =
      PEqualNP.UniformTemplate.dig n t b := by
  have hn : 0 < n := by omega
  unfold PEqualNP.UniformTemplate.dig
  rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1)
  set Pb := n ^ (b - 1)
  have hPa : 0 < Pa := Nat.pow_pos hn
  have hfac : Pb = (Pa * n) * n ^ (b - a - 1) := by
    have : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - a - 1) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    exact this
  have hrem_lt : v * Pa + t % Pa < Pa * n := by
    have h1 : t % Pa < Pa := Nat.mod_lt t hPa
    have h2 : (v + 1) * Pa ≤ n * Pa := Nat.mul_le_mul_right Pa hv
    nlinarith
  have hdiv1 : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / (Pa * n) = t / (Pa * n) := by
    have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa =
        (v * Pa + t % Pa) + (t / (Pa * n)) * (Pa * n) := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos hPa hn), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  have hdiv2 : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb = t / Pb := by
    rw [hfac, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul]
  rw [hdiv2]

private lemma dig_setDig_gt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hba : b < a) (hb1 : 1 ≤ b) (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b =
      PEqualNP.UniformTemplate.dig n t b := by
  have hn : 0 < n := by omega
  unfold PEqualNP.UniformTemplate.dig
  rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1)
  set Pb := n ^ (b - 1)
  have hPb : 0 < Pb := Nat.pow_pos hn
  have hPa_eq : Pa = Pb * (n * n ^ (a - b - 1)) := by
    have : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - b - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    exact this
  set Q := n ^ (a - b - 1)
  have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa =
      t % Pa + ((t / (Pa * n)) * (n * Q * n) + v * (n * Q)) * Pb := by
    rw [hPa_eq]; ring
  have hdiv_s : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb =
      (t % Pa) / Pb + ((t / (Pa * n)) * (Q * n) + v * Q) * n := by
    rw [hrew, Nat.add_mul_div_right _ _ hPb]
    ring
  have ht_rew : t = t % Pa + ((t / Pa) * (n * Q)) * Pb := by
    have h1 := Nat.div_add_mod t Pa
    rw [hPa_eq] at h1 ⊢
    nlinarith
  have hdiv_t : t / Pb = (t % Pa) / Pb + ((t / Pa) * Q) * n := by
    conv_lhs => rw [ht_rew]
    rw [Nat.add_mul_div_right _ _ hPb]
    ring
  rw [hdiv_s, hdiv_t, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

private lemma setDig_comm {n t a b v u : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a ≠ b) (hv : v < n) (hu : u < n) :
    PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t a v) b u =
      PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t b u) a v := by
  have hda : PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t b u) a = PEqualNP.UniformTemplate.dig n t a := by
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact dig_setDig_gt hb1 hlt ha1 hu
    · exact dig_setDig_lt hb1 hgt hu
  have hdb : PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b = PEqualNP.UniformTemplate.dig n t b := by
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact dig_setDig_lt ha1 hlt hv
    · exact dig_setDig_gt ha1 hgt hb1 hv
  have hle_a : PEqualNP.UniformTemplate.dig n t a * n ^ (a - 1) ≤ t := by
    unfold PEqualNP.UniformTemplate.dig
    have h1 := Nat.mul_le_mul_right (n ^ (a - 1)) (Nat.mod_le (t / n ^ (a - 1)) n)
    have h2 : (t / n ^ (a - 1)) * n ^ (a - 1) ≤ t := by rw [Nat.mul_comm]; exact Nat.mul_div_le t _
    omega
  have hle_b : PEqualNP.UniformTemplate.dig n t b * n ^ (b - 1) ≤ t := by
    unfold PEqualNP.UniformTemplate.dig
    have h1 := Nat.mul_le_mul_right (n ^ (b - 1)) (Nat.mod_le (t / n ^ (b - 1)) n)
    have h2 : (t / n ^ (b - 1)) * n ^ (b - 1) ≤ t := by rw [Nat.mul_comm]; exact Nat.mul_div_le t _
    omega
  have hle_ab : PEqualNP.UniformTemplate.dig n t b * n ^ (b - 1) ≤ PEqualNP.UniformTemplate.setDig n t a v := by
    rw [← hdb]
    unfold PEqualNP.UniformTemplate.dig
    set s := PEqualNP.UniformTemplate.setDig n t a v
    have h1 := Nat.mul_le_mul_right (n ^ (b - 1)) (Nat.mod_le (s / n ^ (b - 1)) n)
    have h2 : (s / n ^ (b - 1)) * n ^ (b - 1) ≤ s := by rw [Nat.mul_comm]; exact Nat.mul_div_le s _
    omega
  have hle_ba : PEqualNP.UniformTemplate.dig n t a * n ^ (a - 1) ≤ PEqualNP.UniformTemplate.setDig n t b u := by
    rw [← hda]
    unfold PEqualNP.UniformTemplate.dig
    set s := PEqualNP.UniformTemplate.setDig n t b u
    have h1 := Nat.mul_le_mul_right (n ^ (a - 1)) (Nat.mod_le (s / n ^ (a - 1)) n)
    have h2 : (s / n ^ (a - 1)) * n ^ (a - 1) ≤ s := by rw [Nat.mul_comm]; exact Nat.mul_div_le s _
    omega
  have hL : PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t a v) b u =
      PEqualNP.UniformTemplate.setDig n t a v - PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t a v) b * n ^ (b - 1) + u * n ^ (b - 1) := rfl
  have hR : PEqualNP.UniformTemplate.setDig n (PEqualNP.UniformTemplate.setDig n t b u) a v =
      PEqualNP.UniformTemplate.setDig n t b u - PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t b u) a * n ^ (a - 1) + v * n ^ (a - 1) := rfl
  rw [hL, hR, hdb, hda]
  unfold PEqualNP.UniformTemplate.setDig at hle_ab hle_ba ⊢
  omega

end PEqualNP.Outside.L_lib_25003_aux

theorem PEqualNP.Outside.L_lib_25003 : ∀ (n r m a b w : ℕ) (prv : List ℕ), 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
  PEqualNP.UniformTemplate.evalRule n r m prv [PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex b 1)] (PEqualNP.UniformTemplate.Rule.ex a 1) =
    PEqualNP.UniformTemplate.evalRule n r m prv [PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex a 1)] (PEqualNP.UniformTemplate.Rule.ex b 1) := by
  intro n r m a b w prv ha1 har hb1 hbr
  by_cases hab : a = b
  · subst hab; rfl
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel,
    List.getD_eq_getElem?_getD, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    PEqualNP.Outside.L_lib_25003_aux.testBit_maskOf]
  by_cases ht : t < n ^ r
  · simp only [ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, _, u, hu, hw⟩
      have hlt_b := PEqualNP.Outside.L_lib_25003_aux.setDig_lt hb1 hbr ht hu
      refine ⟨u, hu, hlt_b, v, hv, ?_⟩
      rwa [PEqualNP.Outside.L_lib_25003_aux.setDig_comm hb1 ha1 (Ne.symm hab) hu hv]
    · rintro ⟨u, hu, _, v, hv, hw⟩
      have hlt_a := PEqualNP.Outside.L_lib_25003_aux.setDig_lt ha1 har ht hv
      refine ⟨v, hv, hlt_a, u, hu, ?_⟩
      rwa [PEqualNP.Outside.L_lib_25003_aux.setDig_comm ha1 hb1 hab hv hu]
  · simp [ht]
