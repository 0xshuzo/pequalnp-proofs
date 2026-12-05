import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24706_aux

open PEqualNP.UniformTemplate

private lemma testBit_maskOf_aux (p : ℕ → Bool) :
    ∀ (N t : ℕ),
      Nat.testBit ((List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0) t =
        (decide (t < N) && p t)
  | 0, t => by simp
  | N + 1, t => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := testBit_maskOf_aux p N t
    by_cases hp : p N = true
    · simp only [hp, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        have hge : ¬ (N ≤ t) := by omega
        simp [ht, hlt2, hge]
      · by_cases heq : t = N
        · subst heq
          simp [hp]
        · have hlt2 : ¬ (t < N + 1) := by omega
          have hsub : t - N ≠ 0 := by omega
          have htb : Nat.testBit 1 (t - N) = false := by
            exact Bool.eq_false_iff.mpr (fun h => hsub (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
          simp [ht, hlt2, htb]
    · have hpf : p N = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases ht : t < N
      · have hlt2 : t < N + 1 := by omega
        simp [ht, hlt2]
      · by_cases heq : t = N
        · subst heq; simp [hpf]
        · have hlt2 : ¬ (t < N + 1) := by omega
          simp [ht, hlt2]

private lemma testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) :=
  testBit_maskOf_aux p N t

private lemma evalRule_mono (n r m : ℕ) (prv prv' cur cur' : List ℕ) (rl : Rule)
    (hnot : ∀ i : ℕ, rl ≠ Rule.not i)
    (hprv : ∀ i t : ℕ, Nat.testBit (getRel prv i) t = true → Nat.testBit (getRel prv' i) t = true)
    (hcur : ∀ i t : ℕ, Nat.testBit (getRel cur i) t = true → Nat.testBit (getRel cur' i) t = true) :
    ∀ t : ℕ, Nat.testBit (evalRule n r m prv cur rl) t = true →
      Nat.testBit (evalRule n r m prv' cur' rl) t = true := by
  intro t ht
  cases rl with
  | E a b => exact ht
  | eq a b => exact ht
  | lt a b => exact ht
  | and i k =>
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true] at ht ⊢
    exact ⟨hcur i t ht.1, hcur k t ht.2⟩
  | or i k =>
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true] at ht ⊢
    rcases ht with h | h
    · exact Or.inl (hcur i t h)
    · exact Or.inr (hcur k t h)
  | not i => exact absurd rfl (hnot i)
  | ex a i =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, List.any_eq_true] at ht ⊢
    rcases ht with ⟨htN, v, hv, htb⟩
    exact ⟨htN, v, hv, hcur i (setDig n t a v) htb⟩
  | prev i => exact hprv i t ht

private lemma getRel_append_singleton_mono (cur cur' : List ℕ) (v v' : ℕ)
    (hlen : cur.length = cur'.length)
    (hcur : ∀ i t : ℕ, Nat.testBit (getRel cur i) t = true → Nat.testBit (getRel cur' i) t = true)
    (hv : ∀ t : ℕ, Nat.testBit v t = true → Nat.testBit v' t = true) :
    ∀ i t : ℕ, Nat.testBit (getRel (cur ++ [v]) i) t = true →
      Nat.testBit (getRel (cur' ++ [v']) i) t = true := by
  intro i t ht
  unfold getRel at ht ⊢
  simp only [List.getD_eq_getElem?_getD] at ht ⊢
  set idx := i - 1
  by_cases hlt : idx < cur.length
  · have hlt' : idx < cur'.length := hlen ▸ hlt
    rw [List.getElem?_append_left hlt] at ht
    rw [List.getElem?_append_left hlt']
    have hstep := hcur (idx + 1) t
    unfold getRel at hstep
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD] at hstep
    exact hstep ht
  · by_cases heq : idx = cur.length
    · have heq' : idx = cur'.length := heq.trans hlen
      rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ht
      rw [heq', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv t (by simpa using ht)
    · have hgt : cur.length < idx := by omega
      have hsub : 1 ≤ idx - cur.length := by omega
      rw [List.getElem?_append_right (by omega)] at ht
      have hnone : ([v] : List ℕ)[idx - cur.length]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hnone] at ht
      simp at ht

private lemma foldl_round_mono (n r m : ℕ) (prv prv' : List ℕ)
    (hprv : ∀ i t : ℕ, Nat.testBit (getRel prv i) t = true → Nat.testBit (getRel prv' i) t = true) :
    ∀ (rules : List Rule) (cur cur' : List ℕ),
      (∀ i : ℕ, Rule.not i ∉ rules) →
      cur.length = cur'.length →
      (∀ i t : ℕ, Nat.testBit (getRel cur i) t = true → Nat.testBit (getRel cur' i) t = true) →
      ∀ i t : ℕ,
        Nat.testBit (getRel (rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur) i) t = true →
        Nat.testBit (getRel (rules.foldl (fun c rl => c ++ [evalRule n r m prv' c rl]) cur') i) t = true
  | [], cur, cur', _, _, hcur => hcur
  | rl :: rs, cur, cur', hnot, hlen, hcur => by
    simp only [List.foldl_cons]
    have hnot_hd : ∀ i : ℕ, rl ≠ Rule.not i := by
      intro i heq
      exact hnot i (by simp [heq])
    have hnot_tl : ∀ i : ℕ, Rule.not i ∉ rs := by
      intro i hmem
      exact hnot i (List.mem_cons_of_mem rl hmem)
    apply foldl_round_mono n r m prv prv' hprv rs
      (cur ++ [evalRule n r m prv cur rl]) (cur' ++ [evalRule n r m prv' cur' rl])
      hnot_tl (by simp [hlen])
    exact getRel_append_singleton_mono cur cur' _ _ hlen hcur
      (evalRule_mono n r m prv prv' cur cur' rl hnot_hd hprv hcur)

private lemma round_mono (n r m : ℕ) (rules : List Rule) (prv prv' : List ℕ)
    (hnot : ∀ i : ℕ, Rule.not i ∉ rules)
    (hprv : ∀ i t : ℕ, Nat.testBit (getRel prv i) t = true → Nat.testBit (getRel prv' i) t = true) :
    ∀ i t : ℕ, Nat.testBit (getRel (UniformTemplate.round n r m rules prv) i) t = true →
      Nat.testBit (getRel (UniformTemplate.round n r m rules prv') i) t = true :=
  foldl_round_mono n r m prv prv' hprv rules [] [] hnot rfl (fun _ _ h => h)

lemma main_proof :
∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv prv' : List ℕ),
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ rules) →
  (∀ i t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel prv i) t = true → Nat.testBit (PEqualNP.UniformTemplate.getRel prv' i) t = true) →
  ∀ i t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) i) t = true →
    Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv') i) t = true := by
  intro n r m rules prv prv' hnot hprv
  exact round_mono n r m rules prv prv' hnot hprv

end PEqualNP.Outside.L_lib_24706_aux

theorem PEqualNP.Outside.L_lib_24706 :
∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv prv' : List ℕ),
  (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.not i ∉ rules) →
  (∀ i t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel prv i) t = true → Nat.testBit (PEqualNP.UniformTemplate.getRel prv' i) t = true) →
  ∀ i t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) i) t = true →
    Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv') i) t = true :=
  PEqualNP.Outside.L_lib_24706_aux.main_proof
