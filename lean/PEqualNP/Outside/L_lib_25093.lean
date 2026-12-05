import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25093_aux

open PEqualNP.UniformTemplate

private def isNoPrev : Rule → Bool
  | .prev _ => false
  | _ => true

private def noPrev : List Rule → Bool
  | [] => true
  | rl :: rest => isNoPrev rl && noPrev rest

private lemma evalRule_noPrev (n r m : ℕ) (prv1 prv2 cur : List ℕ) (rl : Rule)
    (h : isNoPrev rl = true) :
    evalRule n r m prv1 cur rl = evalRule n r m prv2 cur rl := by
  cases rl <;> first | rfl | (simp [isNoPrev] at h)

private lemma foldl_round_noPrev (n r m : ℕ) (prv1 prv2 : List ℕ) (rs : List Rule) (hnp : noPrev rs = true) :
    ∀ acc, rs.foldl (fun cur rl => cur ++ [evalRule n r m prv1 cur rl]) acc =
           rs.foldl (fun cur rl => cur ++ [evalRule n r m prv2 cur rl]) acc := by
  induction rs with
  | nil => intro acc; rfl
  | cons rl rest ih =>
    intro acc
    simp only [noPrev, Bool.and_eq_true] at hnp
    simp only [List.foldl_cons]
    rw [evalRule_noPrev n r m prv1 prv2 acc rl hnp.1]
    exact ih hnp.2 _

private lemma round_noPrev (n r m : ℕ) (rs : List Rule) (hnp : noPrev rs = true) (prv1 prv2 : List ℕ) :
    round n r m rs prv1 = round n r m rs prv2 :=
  foldl_round_noPrev n r m prv1 prv2 rs hnp []

private lemma iter_noPrev (n r m : ℕ) (rs : List Rule) (hnp : noPrev rs = true) :
    ∀ k s, 1 ≤ k → iter n r m rs k s = round n r m rs [] := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro s _
    cases k with
    | zero =>
      simp only [iter]
      exact round_noPrev n r m rs hnp s []
    | succ k' =>
      simp only [iter]
      exact ih (round n r m rs s) (by omega)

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
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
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

private lemma eq_mask_iff (N x : ℕ) (hhi : ∀ t, N ≤ t → x.testBit t = false) :
    (x == 2 ^ N - 1) = true ↔ ∀ t, t < N → x.testBit t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    rw [h, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ht
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · simp [ht, hhi t (Nat.le_of_not_lt ht)]

private lemma testBit_not_mask (N x t : ℕ) :
    ((2 ^ N - 1) ^^^ x).testBit t = (decide (t < N) != x.testBit t) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

private lemma dig_lt {n t a : ℕ} (hn : 0 < n) : dig n t a < n :=
  Nat.mod_lt _ hn

private lemma tuple3_exists {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) :
    ∃ t, t < n ^ 3 ∧ dig n t 1 = u ∧ dig n t 2 = v ∧ dig n t 3 = w := by
  have hn : 0 < n := by omega
  refine ⟨u + n * (v + n * w), ?_, ?_, ?_, ?_⟩
  · have h1 : v + n * w < n * n := by nlinarith
    have h2 : u + n * (v + n * w) < n * (n * n) := by nlinarith
    have h3 : n ^ 3 = n * (n * n) := by ring
    omega
  · unfold dig
    simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · unfold dig
    have hp : n ^ (2 - 1) = n := by simp
    rw [hp, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hu, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · unfold dig
    have hp : n ^ (3 - 1) = n * n := by ring
    rw [hp, show u + n * (v + n * w) = (u + n * v) + w * (n * n) by ring]
    have hrem : u + n * v < n * n := by nlinarith
    rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hn hn), Nat.div_eq_of_lt hrem, Nat.zero_add, Nat.mod_eq_of_lt hw]

private lemma tuple4_exists {n a b c d : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    ∃ t, t < n ^ 4 ∧ dig n t 1 = a ∧ dig n t 2 = b ∧ dig n t 3 = c ∧ dig n t 4 = d := by
  have hn : 0 < n := by omega
  refine ⟨a + n * (b + n * (c + n * d)), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : c + n * d < n * n := by nlinarith
    have h2 : b + n * (c + n * d) < n * (n * n) := by nlinarith
    have h3 : a + n * (b + n * (c + n * d)) < n * (n * (n * n)) := by nlinarith
    have h4 : n ^ 4 = n * (n * (n * n)) := by ring
    omega
  · unfold dig
    simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · unfold dig
    have hp : n ^ (2 - 1) = n := by simp
    rw [hp, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · unfold dig
    have hp : n ^ (3 - 1) = n * n := by ring
    rw [hp, show a + n * (b + n * (c + n * d)) = (a + n * b) + (c + n * d) * (n * n) by ring]
    have hrem : a + n * b < n * n := by nlinarith
    rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hn hn), Nat.div_eq_of_lt hrem, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · unfold dig
    have hp : n ^ (4 - 1) = n * n * n := by ring
    rw [hp, show a + n * (b + n * (c + n * d)) = (a + n * (b + n * c)) + d * (n * n * n) by ring]
    have hrem : a + n * (b + n * c) < n * n * n := by
      have : b + n * c < n * n := by nlinarith
      nlinarith
    rw [Nat.add_mul_div_right _ _ (Nat.mul_pos (Nat.mul_pos hn hn) hn), Nat.div_eq_of_lt hrem,
        Nat.zero_add, Nat.mod_eq_of_lt hd]

def R : List Rule := [
  .eq 1 3, .eq 2 4, .eq 1 4,
  .E 1 2, .not 4, .E 2 3, .not 6, .E 3 4, .not 8,
  .E 1 3, .E 2 4, .E 1 4,
  .or 1 2, .or 13 3, .or 14 5, .or 15 7, .or 16 9, .or 17 10, .or 18 11, .or 19 12
]

lemma R_wf : WellFormed 4 false R = true := by decide
lemma R_len : R.length ≤ 32 := by decide
lemma R_noPrev : noPrev R = true := by decide

lemma last_testBit (n m t : ℕ) :
    (getRel (round n 4 m R []) R.length).testBit t =
      (decide (t < n ^ 4) &&
        ((dig n t 1 == dig n t 3) || (dig n t 2 == dig n t 4) || (dig n t 1 == dig n t 4) ||
         !(adj m (dig n t 1) (dig n t 2)) || !(adj m (dig n t 2) (dig n t 3)) ||
         !(adj m (dig n t 3) (dig n t 4)) ||
         adj m (dig n t 1) (dig n t 3) || adj m (dig n t 2) (dig n t 4) || adj m (dig n t 1) (dig n t 4))) := by
  unfold R PEqualNP.UniformTemplate.round
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
    List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.testBit_lor, testBit_maskOf, testBit_not_mask]
  by_cases ht : t < n ^ 4
  · simp [ht, testBit_maskOf, testBit_not_mask]
  · simp [ht, testBit_maskOf, testBit_not_mask]

end PEqualNP.Outside.L_lib_25093_aux

theorem PEqualNP.Outside.L_lib_25093 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ rules.length ≤ 32 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ k : ℕ, rules.length * n ^ 4 ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 4) - 1) = PEqualNP.UniformTemplate.answer n 4 m rules) ∧
    (PEqualNP.UniformTemplate.answer n 4 m rules = true ↔
    (∀ a b c d : ℕ, a < n → b < n → c < n → d < n → a ≠ c → b ≠ d → a ≠ d →
      PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m c d = true →
      (PEqualNP.UniformTemplate.adj m a c = true ∨ PEqualNP.UniformTemplate.adj m b d = true ∨ PEqualNP.UniformTemplate.adj m a d = true))) := by
  open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25093_aux in
  refine ⟨R, R_wf, R_len, ?_⟩
  intro n m hn
  have hlen_pos : 1 ≤ R.length * n ^ 4 := by
    have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have h2 : R.length = 20 := rfl
    nlinarith
  have hans_eq : answer n 4 m R = (getRel (round n 4 m R []) R.length == 2 ^ (n ^ 4) - 1) := by
    unfold answer
    rw [iter_noPrev n 4 m R R_noPrev (R.length * n ^ 4) _ hlen_pos]
  constructor
  · intro k hk
    rw [iter_noPrev n 4 m R R_noPrev k _ (by omega), hans_eq]
  · rw [hans_eq, eq_mask_iff (n ^ 4) _ (fun t ht => by rw [last_testBit]; simp [Nat.not_lt_of_ge ht])]
    constructor
    · intro hall a b c d ha hb hc hd hac hbd had hab hbc hcd
      obtain ⟨t, ht, h1, h2, h3, h4⟩ := tuple4_exists ha hb hc hd
      have hv := hall t ht
      rw [last_testBit, h1, h2, h3, h4] at hv
      simp only [ht, decide_true, Bool.true_and, beq_iff_eq, hab, hbc, hcd,
        Bool.not_true, Bool.or_false, Bool.or_eq_true, hac, hbd, had, false_or] at hv
      rcases hv with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro hprop t ht
      rw [last_testBit]
      simp only [ht, decide_true, Bool.true_and]
      have h1 : dig n t 1 < n := dig_lt (by omega)
      have h2 : dig n t 2 < n := dig_lt (by omega)
      have h3 : dig n t 3 < n := dig_lt (by omega)
      have h4 : dig n t 4 < n := dig_lt (by omega)
      by_cases e13 : dig n t 1 = dig n t 3
      · simp [e13]
      by_cases e24 : dig n t 2 = dig n t 4
      · simp [e24]
      by_cases e14 : dig n t 1 = dig n t 4
      · simp [e14]
      cases hab : adj m (dig n t 1) (dig n t 2)
      · simp
      cases hbc : adj m (dig n t 2) (dig n t 3)
      · simp
      cases hcd : adj m (dig n t 3) (dig n t 4)
      · simp
      rcases hprop (dig n t 1) (dig n t 2) (dig n t 3) (dig n t 4) h1 h2 h3 h4 e13 e24 e14 hab hbc hcd with h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
