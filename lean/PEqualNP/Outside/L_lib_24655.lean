import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24655_aux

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

private lemma maskOf_aux_lt (p : ℕ → Bool) :
    ∀ N : ℕ, (List.range N).foldl (fun acc k => if p k then acc ||| (1 <<< k) else acc) 0 < 2 ^ N
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := maskOf_aux_lt p N
    have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 <<< N < 2 ^ (N + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

private lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

private lemma eq_two_pow_sub_one_iff {x N : ℕ} (hx : x < 2 ^ N) :
    x = 2 ^ N - 1 ↔ ∀ t : ℕ, t < N → Nat.testBit x t = true := by
  constructor
  · intro heq t ht
    rw [heq, Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
      simp [ht, hfalse]

private lemma foldl_round_eq_of_no_prev (n r m : ℕ) (prv prv' : List ℕ) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ i : ℕ, Rule.prev i ∉ rules) →
      rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
        rules.foldl (fun c rl => c ++ [evalRule n r m prv' c rl]) cur
  | [], cur, _ => rfl
  | rl :: rs, cur, h => by
    simp only [List.foldl_cons]
    have hev : evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
      cases rl with
      | prev i => exact absurd (List.mem_cons_self ..) (h i)
      | _ => rfl
    rw [hev]
    exact foldl_round_eq_of_no_prev n r m prv prv' rs _ (fun i hi => h i (List.mem_cons_of_mem rl hi))

private lemma round_eq_of_no_prev (n r m : ℕ) (rules : List Rule) (prv prv' : List ℕ)
    (h : ∀ i : ℕ, Rule.prev i ∉ rules) :
    UniformTemplate.round n r m rules prv = UniformTemplate.round n r m rules prv' :=
  foldl_round_eq_of_no_prev n r m prv prv' rules [] h

private lemma iter_eq_round_of_no_prev (n r m : ℕ) (rules : List Rule)
    (h : ∀ i : ℕ, Rule.prev i ∉ rules) :
    ∀ (k : ℕ) (s : List ℕ), 1 ≤ k →
      iter n r m rules k s = UniformTemplate.round n r m rules []
  | 0, _, hk => by omega
  | 1, s, _ => by
    simp only [iter]
    exact round_eq_of_no_prev n r m rules s [] h
  | k + 2, s, _ => by
    simp only [iter]
    exact iter_eq_round_of_no_prev n r m rules h (k + 1) (UniformTemplate.round n r m rules s) (by omega)

private def T24655 : List Rule :=
  [Rule.lt 1 2, Rule.E 1 2, Rule.not 2, Rule.and 1 3, Rule.ex 1 4, Rule.not 5]

private lemma T24655_no_prev : ∀ i : ℕ, Rule.prev i ∉ T24655 := by
  intro i h
  simp [T24655] at h

private lemma setDig1_eq (n t v : ℕ) :
    setDig n t 1 v = n * (t / n) + v := by
  unfold setDig dig
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mul_one]
  have hdm := Nat.div_add_mod t n
  omega

private lemma setDig1_lt {n t v : ℕ} (ht : t < n ^ 2) (hv : v < n) :
    setDig n t 1 v < n ^ 2 := by
  rw [setDig1_eq]
  have hdiv : t / n < n := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    simpa [Nat.pow_two] using ht
  have hpow : n ^ 2 = n * n := Nat.pow_two n
  nlinarith

private lemma dig_setDig1_1 {n t v : ℕ} (hv : v < n) :
    dig n (setDig n t 1 v) 1 = v := by
  rw [setDig1_eq]
  unfold dig
  simp [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private lemma dig_setDig1_2 {n t v : ℕ} (hv : v < n) :
    dig n (setDig n t 1 v) 2 = dig n t 2 := by
  rw [setDig1_eq]
  unfold dig
  have hn : 0 < n := by omega
  simp [Nat.mul_add_div hn, Nat.div_eq_of_lt hv]

lemma main_proof :
∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 6) t = true ↔
      ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 2) → PEqualNP.UniformTemplate.adj m u (PEqualNP.UniformTemplate.dig n t 2) = true) := by
  intro n m k hn hk T s t ht
  have hs : s = UniformTemplate.round n 2 m T24655 [] :=
    iter_eq_round_of_no_prev n 2 m T24655 T24655_no_prev k _ hk
  rw [hs]
  simp only [T24655, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_eq_getElem?_getD, Nat.sub_self,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, ht, decide_true,
    Bool.true_and, Bool.true_xor, Bool.not_eq_true', List.any_eq_false, List.mem_range]
  constructor
  · intro h u hu
    have hd2 : dig n t 2 < n := Nat.mod_lt _ (by omega)
    have hun : u < n := Nat.lt_trans hu hd2
    have hstep := h u hun
    have hlt' : setDig n t 1 u < n ^ 2 := setDig1_lt ht hun
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf,
      hlt', decide_true, Bool.true_and, Bool.true_xor, dig_setDig1_1 hun, dig_setDig1_2 hun,
      hu] at hstep
    simpa using hstep
  · intro hall u hun
    have hlt' : setDig n t 1 u < n ^ 2 := setDig1_lt ht hun
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf,
      hlt', decide_true, Bool.true_and, Bool.true_xor, dig_setDig1_1 hun, dig_setDig1_2 hun]
    by_cases hu : u < dig n t 2
    · simp [hu, hall u hu]
    · simp [hu]

end PEqualNP.Outside.L_lib_24655_aux

theorem PEqualNP.Outside.L_lib_24655 :
∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 6) t = true ↔
      ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 2) → PEqualNP.UniformTemplate.adj m u (PEqualNP.UniformTemplate.dig n t 2) = true) :=
  PEqualNP.Outside.L_lib_24655_aux.main_proof
