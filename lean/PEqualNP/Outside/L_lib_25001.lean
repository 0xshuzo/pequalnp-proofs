import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25001_aux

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

end PEqualNP.Outside.L_lib_25001_aux

theorem PEqualNP.Outside.L_lib_25001 : ∀ (n r m a w c : ℕ) (prv : List ℕ),
  (∀ t v : ℕ, t < n ^ r → v < n → Nat.testBit c (PEqualNP.UniformTemplate.setDig n t a v) = Nat.testBit c t) →
  PEqualNP.UniformTemplate.evalRule n r m prv [w &&& c] (PEqualNP.UniformTemplate.Rule.ex a 1) =
    PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex a 1) &&& c := by
  intro n r m a w c prv hc
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel,
    List.getD_eq_getElem?_getD, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    Nat.testBit_land, PEqualNP.Outside.L_lib_25001_aux.testBit_maskOf]
  by_cases ht : t < n ^ r
  · simp only [ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, Nat.testBit_land]
    constructor
    · rintro ⟨v, hv, hw, hcv⟩
      rw [hc t v ht hv] at hcv
      exact ⟨⟨v, hv, hw⟩, hcv⟩
    · rintro ⟨⟨v, hv, hw⟩, hct⟩
      exact ⟨v, hv, hw, by rw [hc t v ht hv]; exact hct⟩
  · simp [ht]
