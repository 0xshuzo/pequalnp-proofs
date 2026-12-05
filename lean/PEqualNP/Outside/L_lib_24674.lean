import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24674_aux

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

private def T24674 : List Rule :=
  [Rule.E 1 2, Rule.E 1 3, Rule.E 1 4, Rule.E 2 3, Rule.E 2 4, Rule.E 3 4,
   Rule.and 1 2, Rule.and 3 7, Rule.and 4 8, Rule.and 5 9, Rule.and 6 10, Rule.not 11]

private lemma T24674_no_prev : ∀ i : ℕ, Rule.prev i ∉ T24674 := by
  intro i h
  simp [T24674] at h

private lemma T24674_rel12_lt (n m : ℕ) :
    getRel (UniformTemplate.round n 4 m T24674 []) 12 < 2 ^ (n ^ 4) := by
  simp only [T24674, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_eq_getElem?_getD, Nat.sub_self,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hpos : 0 < 2 ^ (n ^ 4) := Nat.two_pow_pos _
  refine Nat.xor_lt_two_pow (by omega) ?_
  exact Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ (Nat.and_lt_two_pow _ (maskOf_lt (n ^ 4) _)))))

private lemma T24674_testBit_rel12 (n m t : ℕ) (ht : t < n ^ 4) :
    Nat.testBit (getRel (UniformTemplate.round n 4 m T24674 []) 12) t =
      !(adj m (dig n t 3) (dig n t 4) &&
        (adj m (dig n t 2) (dig n t 4) &&
        (adj m (dig n t 2) (dig n t 3) &&
        (adj m (dig n t 1) (dig n t 4) &&
        (adj m (dig n t 1) (dig n t 2) && adj m (dig n t 1) (dig n t 3)))))) := by
  simp only [T24674, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
    List.cons_append, evalRule, getRel, List.getD_eq_getElem?_getD, Nat.sub_self,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_and, testBit_maskOf, ht,
    decide_true, Bool.true_and, Bool.true_xor]

private lemma pack4_lt {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    a + n * (b + n * (c + n * d)) < n ^ 4 := by
  have h1 : c + n * d < n * n := by nlinarith
  have h2 : b + n * (c + n * d) < n * (n * n) := by nlinarith
  have h3 : a + n * (b + n * (c + n * d)) < n * (n * (n * n)) := by nlinarith
  have hpow : n ^ 4 = n * (n * (n * n)) := by ring
  omega

private lemma dig_pack4 {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    dig n (a + n * (b + n * (c + n * d))) 1 = a ∧
    dig n (a + n * (b + n * (c + n * d))) 2 = b ∧
    dig n (a + n * (b + n * (c + n * d))) 3 = c ∧
    dig n (a + n * (b + n * (c + n * d))) 4 = d := by
  have hn : 0 < n := by omega
  have h1 : (a + n * (b + n * (c + n * d))) / n = b + n * (c + n * d) := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (a + n * (b + n * (c + n * d))) / (n ^ 2) = c + n * d := by
    rw [show n ^ 2 = n * n by ring, ← Nat.div_div_eq_div_mul, h1,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h3 : (a + n * (b + n * (c + n * d))) / (n ^ 3) = d := by
    rw [show n ^ 3 = n ^ 2 * n by ring, ← Nat.div_div_eq_div_mul, h2,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dig; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · unfold dig; simp [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · unfold dig; simp [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · unfold dig; simp [h3, Nat.mod_eq_of_lt hd]

lemma main_proof :
∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 1 4, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.E 2 4, PEqualNP.UniformTemplate.Rule.E 3 4, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 4 8, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.not 11]
  PEqualNP.UniformTemplate.WellFormed 4 false T = true ∧
  (∀ k : ℕ, 1 ≤ k → PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)) 12 = PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m T 1 (T.map fun _ => 0)) 12) ∧
  (PEqualNP.UniformTemplate.answer n 4 m T = true ↔ ¬ ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true) := by
  intro n m hn T
  change WellFormed 4 false T24674 = true ∧
    (∀ k : ℕ, 1 ≤ k → getRel (iter n 4 m T24674 k (T24674.map fun _ => 0)) 12 =
      getRel (iter n 4 m T24674 1 (T24674.map fun _ => 0)) 12) ∧
    (answer n 4 m T24674 = true ↔ ¬ ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧
      adj m a b = true ∧ adj m a c = true ∧ adj m a d = true ∧
      adj m b c = true ∧ adj m b d = true ∧ adj m c d = true)
  refine ⟨by decide, ?_, ?_⟩
  · intro k hk
    rw [iter_eq_round_of_no_prev n 4 m T24674 T24674_no_prev k _ hk,
        iter_eq_round_of_no_prev n 4 m T24674 T24674_no_prev 1 _ (by omega)]
  · unfold answer
    have hclk : 1 ≤ T24674.length * n ^ 4 := by
      have hpow : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
      have hlen : T24674.length = 12 := rfl
      rw [hlen]; omega
    rw [iter_eq_round_of_no_prev n 4 m T24674 T24674_no_prev _ _ hclk]
    change (getRel (UniformTemplate.round n 4 m T24674 []) 12 == 2 ^ (n ^ 4) - 1) = true ↔ _
    rw [beq_iff_eq, eq_two_pow_sub_one_iff (T24674_rel12_lt n m)]
    constructor
    · intro hall ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩
      let t := a + n * (b + n * (c + n * d))
      have ht : t < n ^ 4 := pack4_lt ha hb hc hd
      have htb := hall t ht
      rw [T24674_testBit_rel12 n m t ht] at htb
      obtain ⟨hd1, hd2, hd3, hd4⟩ := dig_pack4 ha hb hc hd
      simp [t, hd1, hd2, hd3, hd4, hab, hac, had, hbc, hbd, hcd] at htb
    · intro hno t ht
      rw [T24674_testBit_rel12 n m t ht]
      by_contra hne
      have htb : (adj m (dig n t 3) (dig n t 4) &&
          (adj m (dig n t 2) (dig n t 4) &&
          (adj m (dig n t 2) (dig n t 3) &&
          (adj m (dig n t 1) (dig n t 4) &&
          (adj m (dig n t 1) (dig n t 2) && adj m (dig n t 1) (dig n t 3)))))) = true := by
        cases h : (adj m (dig n t 3) (dig n t 4) &&
          (adj m (dig n t 2) (dig n t 4) &&
          (adj m (dig n t 2) (dig n t 3) &&
          (adj m (dig n t 1) (dig n t 4) &&
          (adj m (dig n t 1) (dig n t 2) && adj m (dig n t 1) (dig n t 3))))))
        · rw [h] at hne; exact absurd rfl hne
        · rfl
      simp only [Bool.and_eq_true] at htb
      exact hno ⟨dig n t 1, dig n t 2, dig n t 3, dig n t 4,
        Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
        htb.2.2.2.2.1, htb.2.2.2.2.2, htb.2.2.2.1, htb.2.2.1, htb.2.1, htb.1⟩

end PEqualNP.Outside.L_lib_24674_aux

theorem PEqualNP.Outside.L_lib_24674 :
∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.E 1 4, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.E 2 4, PEqualNP.UniformTemplate.Rule.E 3 4, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.and 4 8, PEqualNP.UniformTemplate.Rule.and 5 9, PEqualNP.UniformTemplate.Rule.and 6 10, PEqualNP.UniformTemplate.Rule.not 11]
  PEqualNP.UniformTemplate.WellFormed 4 false T = true ∧
  (∀ k : ℕ, 1 ≤ k → PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)) 12 = PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m T 1 (T.map fun _ => 0)) 12) ∧
  (PEqualNP.UniformTemplate.answer n 4 m T = true ↔ ¬ ∃ a b c d : ℕ, a < n ∧ b < n ∧ c < n ∧ d < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m a d = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧ PEqualNP.UniformTemplate.adj m b d = true ∧ PEqualNP.UniformTemplate.adj m c d = true) :=
  PEqualNP.Outside.L_lib_24674_aux.main_proof
