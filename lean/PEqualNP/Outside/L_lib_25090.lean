import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25090_aux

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
    | zero => simp only [iter]; exact round_noPrev n r m rs hnp s []
    | succ k' => simp only [iter]; exact ih (round n r m rs s) (by omega)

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
  · intro h t ht; rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
  · intro hall
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · simp [ht, hhi t (Nat.le_of_not_lt ht)]

private lemma testBit_not_mask (N x t : ℕ) :
    ((2 ^ N - 1) ^^^ x).testBit t = (decide (t < N) != x.testBit t) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

private lemma dig_lt {n t a : ℕ} (hn : 0 < n) : dig n t a < n := Nat.mod_lt _ hn

private lemma setDig_decomp (n t a v : ℕ) (hn : 0 < n) :
    setDig n t a v =
      (t / (n ^ (a - 1) * n)) * (n ^ (a - 1) * n) + v * n ^ (a - 1) + t % n ^ (a - 1) := by
  unfold setDig dig
  set P := n ^ (a - 1)
  have h1 : t = (t / P) * P + t % P := by have := Nat.div_add_mod t P; rw [Nat.mul_comm] at this; omega
  have h2 : t / P = ((t / P) / n) * n + (t / P) % n := by have := Nat.div_add_mod (t / P) n; rw [Nat.mul_comm] at this; omega
  have h3 : (t / P) / n = t / (P * n) := Nat.div_div_eq_div_mul t P n
  rw [h3] at h2
  have h4 : t = (t / (P * n)) * (P * n) + ((t / P) % n) * P + t % P := by nlinarith
  omega

private lemma setDig_lt {n r t a v : ℕ} (ha1 : 1 ≤ a) (har : a ≤ r) (ht : t < n ^ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  have hn : 0 < n := by omega
  rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1)
  have hP : 0 < P := Nat.pow_pos hn
  have hnr : n ^ r = (P * n) * n ^ (r - a) := by
    have : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  have hq : t / (P * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hn)]; rw [Nat.mul_comm] at hnr; omega
  have hmod : t % P < P := Nat.mod_lt t hP
  have hvP : v * P + t % P < P * n := by have := Nat.mul_le_mul_right P hv; nlinarith
  have htot : (t / (P * n) + 1) * (P * n) ≤ n ^ r := by rw [hnr, Nat.mul_comm (P * n)]; exact Nat.mul_le_mul_right (P * n) hq
  nlinarith

private lemma dig_setDig_self {n t a v : ℕ} (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set P := n ^ (a - 1); have hP : 0 < P := Nat.pow_pos hn
  have hdiv : ((t / (P * n)) * (P * n) + v * P + t % P) / P = (t / (P * n)) * n + v := by
    have hrew : (t / (P * n)) * (P * n) + v * P + t % P = t % P + ((t / (P * n)) * n + v) * P := by ring
    rw [hrew, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (Nat.mod_lt t hP), Nat.zero_add]
  rw [hdiv, Nat.mul_add_mod_of_lt hv]

private lemma dig_setDig_lt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1); set Pb := n ^ (b - 1); have hPa : 0 < Pa := Nat.pow_pos hn
  have hfac : Pb = (Pa * n) * n ^ (b - a - 1) := by
    have : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - a - 1) := by rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  have hrem_lt : v * Pa + t % Pa < Pa * n := by have := Nat.mod_lt t hPa; have := Nat.mul_le_mul_right Pa hv; nlinarith
  have hdiv1 : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / (Pa * n) = t / (Pa * n) := by
    have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa = (v * Pa + t % Pa) + (t / (Pa * n)) * (Pa * n) := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos hPa hn), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
  rw [show ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb = t / Pb by
    rw [hfac, ← Nat.div_div_eq_div_mul, hdiv1, Nat.div_div_eq_div_mul]]

private lemma dig_setDig_gt {n t a b v : ℕ} (ha1 : 1 ≤ a) (hba : b < a) (hb1 : 1 ≤ b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hn : 0 < n := by omega
  unfold dig; rw [setDig_decomp n t a v hn]
  set Pa := n ^ (a - 1); set Pb := n ^ (b - 1); have hPb : 0 < Pb := Nat.pow_pos hn
  have hPa_eq : Pa = Pb * (n * n ^ (a - b - 1)) := by
    have : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - b - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    exact this
  set Q := n ^ (a - b - 1)
  have hrew : (t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa =
      t % Pa + ((t / (Pa * n)) * (n * Q * n) + v * (n * Q)) * Pb := by rw [hPa_eq]; ring
  have hdiv_s : ((t / (Pa * n)) * (Pa * n) + v * Pa + t % Pa) / Pb =
      (t % Pa) / Pb + ((t / (Pa * n)) * (Q * n) + v * Q) * n := by
    rw [hrew, Nat.add_mul_div_right _ _ hPb]; ring
  have ht_rew : t = t % Pa + ((t / Pa) * (n * Q)) * Pb := by
    have h1 := Nat.div_add_mod t Pa; rw [hPa_eq] at h1 ⊢; nlinarith
  have hdiv_t : t / Pb = (t % Pa) / Pb + ((t / Pa) * Q) * n := by
    conv_lhs => rw [ht_rew]
    rw [Nat.add_mul_div_right _ _ hPb]; ring
  rw [hdiv_s, hdiv_t, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

private lemma tuple3_exists {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) :
    ∃ t, t < n ^ 3 ∧ dig n t 1 = u ∧ dig n t 2 = v ∧ dig n t 3 = w := by
  have hn : 0 < n := by omega
  refine ⟨u + n * (v + n * w), ?_, ?_, ?_, ?_⟩
  · have h1 : v + n * w < n * n := by nlinarith
    have h2 : u + n * (v + n * w) < n * (n * n) := by nlinarith
    have h3 : n ^ 3 = n * (n * n) := by ring
    omega
  · unfold dig; simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  · unfold dig; have hp : n ^ (2 - 1) = n := by simp
    rw [hp, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hu, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · unfold dig; have hp : n ^ (3 - 1) = n * n := by ring
    rw [hp, show u + n * (v + n * w) = (u + n * v) + w * (n * n) by ring]
    have hrem : u + n * v < n * n := by nlinarith
    rw [Nat.add_mul_div_right _ _ (Nat.mul_pos hn hn), Nat.div_eq_of_lt hrem, Nat.zero_add, Nat.mod_eq_of_lt hw]

def R : List Rule := [
  .eq 1 2, .E 1 2, .or 1 2, .not 3,
  .eq 1 3, .E 1 3, .or 5 6, .not 7,
  .E 2 3, .and 4 8, .and 10 9,
  .ex 2 11, .ex 3 12, .not 13, .ex 1 14
]

lemma R_wf : WellFormed 3 false R = true := by decide
lemma R_len : R.length ≤ 20 := by decide
lemma R_noPrev : noPrev R = true := by decide

lemma eval_r11 (n m t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m R []) 11).testBit t =
      (!(dig n t 1 == dig n t 2) && !adj m (dig n t 1) (dig n t 2) &&
       !(dig n t 1 == dig n t 3) && !adj m (dig n t 1) (dig n t 3) &&
       adj m (dig n t 2) (dig n t 3)) := by
  unfold R PEqualNP.UniformTemplate.round
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
    List.nil_append, List.cons_append, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp [Nat.testBit_land, Nat.testBit_lor, testBit_maskOf, testBit_not_mask, ht, Bool.and_assoc]

lemma eval_r12 (n m t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m R []) 12).testBit t = true ↔
      ∃ u < n, u ≠ dig n t 1 ∧ adj m (dig n t 1) u = false ∧
        dig n t 3 ≠ dig n t 1 ∧ adj m (dig n t 1) (dig n t 3) = false ∧ adj m u (dig n t 3) = true := by
  have hstep : (getRel (round n 3 m R []) 12).testBit t =
      (List.range n).any (fun u => (getRel (round n 3 m R []) 11).testBit (setDig n t 2 u)) := by
    unfold R PEqualNP.UniformTemplate.round
    simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
      List.nil_append, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      testBit_maskOf, ht, decide_true, Bool.true_and]
  rw [hstep, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hb⟩
    rw [List.mem_range] at hu
    have hlt := setDig_lt (r := 3) (a := 2) (by omega) (by omega) ht hu
    rw [eval_r11 n m _ hlt, dig_setDig_self hu,
        dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hu,
        dig_setDig_lt (a := 2) (b := 3) (by omega) (by omega) hu] at hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
    exact ⟨u, hu, hb.1.1.1.1.symm, hb.1.1.1.2, hb.1.1.2.symm, hb.1.2, hb.2⟩
  · rintro ⟨u, hu, hu1, ha1, h31, ha2, ha3⟩
    have hlt := setDig_lt (r := 3) (a := 2) (by omega) (by omega) ht hu
    refine ⟨u, List.mem_range.mpr hu, ?_⟩
    rw [eval_r11 n m _ hlt, dig_setDig_self hu,
        dig_setDig_gt (a := 2) (b := 1) (by omega) (by omega) (by omega) hu,
        dig_setDig_lt (a := 2) (b := 3) (by omega) (by omega) hu]
    simp [hu1.symm, ha1, h31.symm, ha2, ha3]

lemma eval_r13 (n m t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m R []) 13).testBit t = true ↔
      ∃ u < n, ∃ v < n, u ≠ dig n t 1 ∧ v ≠ dig n t 1 ∧
        adj m (dig n t 1) u = false ∧ adj m (dig n t 1) v = false ∧ adj m u v = true := by
  have hstep : (getRel (round n 3 m R []) 13).testBit t =
      (List.range n).any (fun v => (getRel (round n 3 m R []) 12).testBit (setDig n t 3 v)) := by
    unfold R PEqualNP.UniformTemplate.round
    simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
      List.nil_append, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      testBit_maskOf, ht, decide_true, Bool.true_and]
  rw [hstep, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hb⟩
    rw [List.mem_range] at hv
    have hlt := setDig_lt (r := 3) (a := 3) (by omega) (by omega) ht hv
    rw [eval_r12 n m _ hlt, dig_setDig_self hv,
        dig_setDig_gt (a := 3) (b := 1) (by omega) (by omega) (by omega) hv] at hb
    rcases hb with ⟨u, hu, hu1, ha1, hv1, ha2, ha3⟩
    exact ⟨u, hu, v, hv, hu1, hv1, ha1, ha2, ha3⟩
  · rintro ⟨u, hu, v, hv, hu1, hv1, ha1, ha2, ha3⟩
    have hlt := setDig_lt (r := 3) (a := 3) (by omega) (by omega) ht hv
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    rw [eval_r12 n m _ hlt, dig_setDig_self hv,
        dig_setDig_gt (a := 3) (b := 1) (by omega) (by omega) (by omega) hv]
    exact ⟨u, hu, hu1, ha1, hv1, ha2, ha3⟩

lemma last_hi (n m t : ℕ) (ht : n ^ 3 ≤ t) :
    (getRel (round n 3 m R []) R.length).testBit t = false := by
  unfold R PEqualNP.UniformTemplate.round
  simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
    List.length_cons, List.length_nil, List.nil_append, List.cons_append,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, testBit_maskOf]
  simp [Nat.not_lt_of_ge ht]

lemma last_testBit (n m t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m R []) R.length).testBit t = true ↔
      ∃ a < n, ∀ u v, u < n → v < n → u ≠ a → v ≠ a →
        adj m a u = false → adj m a v = false → adj m u v = false := by
  have hstep : (getRel (round n 3 m R []) R.length).testBit t =
      (List.range n).any (fun a => (decide (setDig n t 1 a < n ^ 3) != (getRel (round n 3 m R []) 13).testBit (setDig n t 1 a))) := by
    unfold R PEqualNP.UniformTemplate.round
    simp only [List.foldl_cons, List.foldl_nil, evalRule, getRel,
      List.length_cons, List.length_nil, List.nil_append, List.cons_append,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, testBit_maskOf, testBit_not_mask, ht, decide_true, Bool.true_and]
  rw [hstep, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    have hlt := setDig_lt (r := 3) (a := 1) (by omega) (by omega) ht ha
    simp only [hlt, decide_true, Bool.true_bne, Bool.not_eq_true'] at hb
    refine ⟨a, ha, fun u v hu hv hua hva ha1 ha2 => ?_⟩
    cases huv : adj m u v
    · rfl
    · exfalso
      have h13 : (getRel (round n 3 m R []) 13).testBit (setDig n t 1 a) = true := by
        rw [eval_r13 n m _ hlt, dig_setDig_self ha]
        exact ⟨u, hu, v, hv, hua, hva, ha1, ha2, huv⟩
      rw [h13] at hb; exact Bool.noConfusion hb
  · rintro ⟨a, ha, hgood⟩
    have hlt := setDig_lt (r := 3) (a := 1) (by omega) (by omega) ht ha
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    simp only [hlt, decide_true, Bool.true_bne, Bool.not_eq_true']
    cases h13 : (getRel (round n 3 m R []) 13).testBit (setDig n t 1 a)
    · rfl
    · exfalso
      rw [eval_r13 n m _ hlt, dig_setDig_self ha] at h13
      rcases h13 with ⟨u, hu, v, hv, hua, hva, ha1, ha2, huv⟩
      have := hgood u v hu hv hua hva ha1 ha2
      rw [this] at huv; exact Bool.noConfusion huv

end PEqualNP.Outside.L_lib_25090_aux

theorem PEqualNP.Outside.L_lib_25090 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 false rules = true ∧ rules.length ≤ 20 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
    (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
    (∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
      PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false → PEqualNP.UniformTemplate.adj m u v = false)) := by
  open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25090_aux in
  refine ⟨R, R_wf, R_len, ?_⟩
  intro n m hn
  have hlen_pos : 1 ≤ R.length * n ^ 3 := by
    have h1 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    have h2 : R.length = 15 := rfl
    nlinarith
  have hans_eq : answer n 3 m R = (getRel (round n 3 m R []) R.length == 2 ^ (n ^ 3) - 1) := by
    unfold answer; rw [iter_noPrev n 3 m R R_noPrev (R.length * n ^ 3) _ hlen_pos]
  constructor
  · intro k hk; rw [iter_noPrev n 3 m R R_noPrev k _ (by omega), hans_eq]
  · rw [hans_eq, eq_mask_iff (n ^ 3) _ (last_hi n m)]
    constructor
    · intro hall
      have h0 : 0 < n ^ 3 := Nat.pow_pos (by omega)
      exact (last_testBit n m 0 h0).mp (hall 0 h0)
    · intro hex t ht
      exact (last_testBit n m t ht).mpr hex
