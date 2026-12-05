import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24816_aux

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
        · subst heq; simp [hp]
        · have hlt2 : ¬ (t < N + 1) := by omega
          have hsub : t - N ≠ 0 := by omega
          have htb : Nat.testBit 1 (t - N) = false :=
            Bool.eq_false_iff.mpr (fun h => hsub (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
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
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hpow
    split_ifs
    · exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) h1
    · exact Nat.lt_trans ih hpow

private lemma maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N :=
  maskOf_aux_lt p N

private lemma eq_two_pow_sub_one_iff {x N : ℕ} (hx : x < 2 ^ N) :
    x = 2 ^ N - 1 ↔ ∀ t : ℕ, t < N → Nat.testBit x t = true := by
  constructor
  · intro heq t ht
    rw [heq, Nat.testBit_two_pow_sub_one]; simp [ht]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, hall t ht]
    · have hle : 2 ^ N ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hfalse : Nat.testBit x t = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx hle)
      simp [ht, hfalse]

private lemma getRel_lt_of_forall {l : List ℕ} {B : ℕ} (hB : 0 < B) (hl : ∀ x ∈ l, x < B) (i : ℕ) :
    getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i - 1]? with
  | none => simpa using hB
  | some v => exact hl v (List.mem_of_getElem? h)

private lemma evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) (hcur : ∀ x ∈ cur, x < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  have hpos : 0 < 2 ^ (n ^ r) := Nat.two_pow_pos _
  cases rl with
  | E _ _ => exact maskOf_lt (n ^ r) _
  | eq _ _ => exact maskOf_lt (n ^ r) _
  | lt _ _ => exact maskOf_lt (n ^ r) _
  | and _ k => exact Nat.and_lt_two_pow _ (getRel_lt_of_forall hpos hcur k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt_of_forall hpos hcur i) (getRel_lt_of_forall hpos hcur k)
  | not i => exact Nat.xor_lt_two_pow (by omega) (getRel_lt_of_forall hpos hcur i)
  | ex _ _ => exact maskOf_lt (n ^ r) _
  | prev i => exact getRel_lt_of_forall hpos hprv i

private lemma foldl_round_lt (n r m : ℕ) (prv : List ℕ) (hprv : ∀ x ∈ prv, x < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ),
      (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x < 2 ^ (n ^ r)
  | [], cur, hcur => hcur
  | rl :: rs, cur, hcur => by
    simp only [List.foldl_cons]
    apply foldl_round_lt n r m prv hprv rs (cur ++ [evalRule n r m prv cur rl])
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hcur x hx
    · exact evalRule_lt n r m prv cur rl hprv hcur

private lemma iter_lt (n r m : ℕ) (rules : List Rule) :
    ∀ (k : ℕ) (s : List ℕ),
      (∀ x ∈ s, x < 2 ^ (n ^ r)) →
      ∀ x ∈ iter n r m rules k s, x < 2 ^ (n ^ r)
  | 0, _, hs => hs
  | k + 1, s, hs => iter_lt n r m rules k _ (foldl_round_lt n r m s hs rules [] (by simp))

private lemma getRel_append_end (l : List ℕ) (v : ℕ) :
    getRel (l ++ [v]) (l.length + 1) = v := by
  unfold getRel
  simp [List.getD_eq_getElem?_getD]

private lemma getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  have hlt : i - 1 < l1.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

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

private lemma iter_eq_round_of_no_prev (n r m : ℕ) (rules : List Rule)
    (h : ∀ i : ℕ, Rule.prev i ∉ rules) :
    ∀ (k : ℕ) (s : List ℕ), 1 ≤ k →
      iter n r m rules k s = UniformTemplate.round n r m rules []
  | 0, _, hk => by omega
  | 1, s, _ => foldl_round_eq_of_no_prev n r m s [] rules [] h
  | k + 2, s, _ => iter_eq_round_of_no_prev n r m rules h (k + 1) _ (by omega)

-- Programmatic conjunction builder:
-- Each item is (isEdge, a, b):
--   isEdge = true  -> adj (dig a) (dig b) = true  (2 rules: E a b, and acc (acc+1))
--   isEdge = false -> dig a ≠ dig b               (3 rules: eq a b, not (acc+1), and acc (acc+2))
private def stepRules (L : ℕ) : (Bool × ℕ × ℕ) → List Rule
  | (true, a, b)  => [Rule.E a b, Rule.and L (L + 1)]
  | (false, a, b) => [Rule.eq a b, Rule.not (L + 1), Rule.and L (L + 2)]

private def buildBody : List Rule → List (Bool × ℕ × ℕ) → List Rule
  | acc, [] => acc
  | acc, it :: rest => buildBody (acc ++ stepRules acc.length it) rest

private def buildRules (items : List (Bool × ℕ × ℕ)) : List Rule :=
  let body := buildBody [Rule.eq 1 1] items
  body ++ [Rule.not body.length]

private def itemHolds (n m t : ℕ) : (Bool × ℕ × ℕ) → Bool
  | (true, a, b)  => adj m (dig n t a) (dig n t b)
  | (false, a, b) => !(dig n t a == dig n t b)

private lemma buildBody_len_ge : ∀ (items : List (Bool × ℕ × ℕ)) (acc : List Rule),
    acc.length ≤ (buildBody acc items).length
  | [], _ => Nat.le_refl _
  | it :: rest, acc =>
    Nat.le_trans (by simp [stepRules]) (buildBody_len_ge rest (acc ++ stepRules acc.length it))

private lemma wfAux_append (r d : ℕ) (o : Bool) :
    ∀ (A B : List Rule) (j : ℕ),
      wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B)
  | [], B, j => by simp [wfAux]
  | a :: As, B, j => by
    simp only [List.cons_append, wfAux, List.length_cons]
    rw [wfAux_append r d o As B (j + 1)]
    have heq : j + 1 + As.length = j + (As.length + 1) := by omega
    rw [heq, Bool.and_assoc]

private lemma buildBody_wf (r d : ℕ) :
    ∀ (items : List (Bool × ℕ × ℕ)) (acc : List Rule),
      1 ≤ acc.length →
      wfAux r d false 0 acc = true →
      (∀ it ∈ items, 1 ≤ it.2.1 ∧ it.2.1 ≤ r ∧ 1 ≤ it.2.2 ∧ it.2.2 ≤ r) →
      wfAux r d false 0 (buildBody acc items) = true
  | [], acc, _, hwf, _ => hwf
  | it :: rest, acc, hlen, hwf, hit => by
    simp only [buildBody]
    apply buildBody_wf r d rest (acc ++ stepRules acc.length it)
      (by simp; omega) ?_ (fun x hx => hit x (List.mem_cons_of_mem it hx))
    rw [wfAux_append, hwf, Bool.true_and, Nat.zero_add]
    have h1 := hit it (List.mem_cons_self ..)
    rcases it with ⟨isE, a, b⟩
    cases isE <;> simp only [stepRules, wfAux, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at h1 ⊢ <;> omega

private lemma buildBody_no_prev :
    ∀ (items : List (Bool × ℕ × ℕ)) (acc : List Rule),
      (∀ i : ℕ, Rule.prev i ∉ acc) →
      ∀ i : ℕ, Rule.prev i ∉ buildBody acc items
  | [], acc, h => h
  | it :: rest, acc, h => by
    simp only [buildBody]
    apply buildBody_no_prev rest (acc ++ stepRules acc.length it)
    intro i hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact h i h1
    · rcases it with ⟨isE, a, b⟩
      cases isE <;> simp [stepRules] at h2

private lemma eval_stepRules (n r m t : ℕ) (ht : t < n ^ r) (cur : List ℕ)
    (hlen : 1 ≤ cur.length) (it : Bool × ℕ × ℕ) :
    let cur' := (stepRules cur.length it).foldl (fun c rl => c ++ [evalRule n r m [] c rl]) cur
    cur'.length = cur.length + (stepRules cur.length it).length ∧
    Nat.testBit (getRel cur' cur'.length) t =
      (Nat.testBit (getRel cur cur.length) t && itemHolds n m t it) := by
  rcases it with ⟨isE, a, b⟩
  cases isE with
  | true =>
    simp only [stepRules, List.foldl_cons, List.foldl_nil, evalRule, itemHolds]
    refine ⟨by simp, ?_⟩
    set w := maskOf (n ^ r) (fun t => adj m (dig n t a) (dig n t b))
    have h1 : getRel (cur ++ [w]) (cur.length + 1) = w := getRel_append_end cur w
    have h2 : getRel (cur ++ [w]) cur.length = getRel cur cur.length :=
      getRel_append_left cur [w] cur.length hlen (Nat.le_refl _)
    rw [h1, h2]
    have hlen2 : (cur ++ [w] ++ [getRel cur cur.length &&& w]).length = (cur ++ [w]).length + 1 := by simp
    rw [hlen2, getRel_append_end, Nat.testBit_and, testBit_maskOf, decide_eq_true ht, Bool.true_and]
  | false =>
    simp only [stepRules, List.foldl_cons, List.foldl_nil, evalRule, itemHolds]
    refine ⟨by simp, ?_⟩
    set w1 := maskOf (n ^ r) (fun t => dig n t a == dig n t b)
    set w2 := (2 ^ (n ^ r) - 1) ^^^ w1
    have h1 : getRel (cur ++ [w1]) (cur.length + 1) = w1 := getRel_append_end cur w1
    rw [h1]
    have h2 : getRel (cur ++ [w1] ++ [w2]) (cur.length + 2) = w2 := by
      have : cur.length + 2 = (cur ++ [w1]).length + 1 := by simp
      rw [this]; exact getRel_append_end (cur ++ [w1]) w2
    have hL : getRel (cur ++ [w1] ++ [w2]) cur.length = getRel cur cur.length := by
      rw [List.append_assoc]
      exact getRel_append_left cur _ cur.length hlen (Nat.le_refl _)
    rw [h2, hL]
    have hlen3 : (cur ++ [w1] ++ [w2] ++ [getRel cur cur.length &&& w2]).length =
        (cur ++ [w1] ++ [w2]).length + 1 := by simp
    rw [hlen3, getRel_append_end, Nat.testBit_and]
    simp only [w2, w1, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf,
      ht, decide_true, Bool.true_and, Bool.true_xor]

private lemma eval_buildBody (n r m t : ℕ) (ht : t < n ^ r) :
    ∀ (items : List (Bool × ℕ × ℕ)) (acc : List Rule),
      1 ≤ acc.length →
      let cur := UniformTemplate.round n r m acc []
      cur.length = acc.length →
      let res := UniformTemplate.round n r m (buildBody acc items) []
      res.length = (buildBody acc items).length ∧
      Nat.testBit (getRel res res.length) t =
        (Nat.testBit (getRel cur cur.length) t && items.all (itemHolds n m t))
  | [], acc, _, hlen => ⟨hlen, by simp [buildBody]⟩
  | it :: rest, acc, hacc, hlen => by
    simp only [buildBody, List.all_cons]
    have hstep_fold : UniformTemplate.round n r m (acc ++ stepRules acc.length it) [] =
        (stepRules (UniformTemplate.round n r m acc []).length it).foldl
          (fun c rl => c ++ [evalRule n r m [] c rl]) (UniformTemplate.round n r m acc []) := by
      rw [hlen]
      unfold UniformTemplate.round
      rw [List.foldl_append]
    obtain ⟨hslen, hsbit⟩ := eval_stepRules n r m t ht (UniformTemplate.round n r m acc []) (by omega) it
    have hnewlen : (UniformTemplate.round n r m (acc ++ stepRules acc.length it) []).length =
        (acc ++ stepRules acc.length it).length := by
      rw [hstep_fold, hslen, hlen, List.length_append]
    obtain ⟨hrlen, hrbit⟩ := eval_buildBody n r m t ht rest (acc ++ stepRules acc.length it)
      (by simp; omega) hnewlen
    refine ⟨hrlen, ?_⟩
    rw [hrbit, hstep_fold, hsbit, Bool.and_assoc]

-- The 7-vertex gadget items (1-based variable indices 1..7 for g 0..g 6):
-- 11 edges: (2,4),(3,4),(1,5),(3,5),(1,6),(2,6),(1,7),(2,7),(4,5),(4,7),(5,6)
-- 10 non-edge distinctness pairs: (1,2),(1,3),(1,4),(2,3),(2,5),(3,6),(3,7),(4,6),(5,7),(6,7)
private def gadgetItems : List (Bool × ℕ × ℕ) :=
  [(true, 2, 4), (true, 3, 4), (true, 1, 5), (true, 3, 5), (true, 1, 6), (true, 2, 6),
   (true, 1, 7), (true, 2, 7), (true, 4, 5), (true, 4, 7), (true, 5, 6),
   (false, 1, 2), (false, 1, 3), (false, 1, 4), (false, 2, 3), (false, 2, 5),
   (false, 3, 6), (false, 3, 7), (false, 4, 6), (false, 5, 7), (false, 6, 7)]

private def gadgetRules : List Rule := buildRules gadgetItems

private lemma gadgetRules_len : gadgetRules.length = 54 := by decide

private lemma adj_ne {m u v : ℕ} (h : adj m u v = true) : u ≠ v := by
  unfold adj at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1

private def pack7 (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  g 0 + n * (g 1 + n * (g 2 + n * (g 3 + n * (g 4 + n * (g 5 + n * g 6)))))

private lemma pack7_lt {n : ℕ} {g : ℕ → ℕ} (hg : ∀ i < 7, g i < n) :
    pack7 n g < n ^ 7 := by
  have h0 := hg 0 (by omega); have h1 := hg 1 (by omega); have h2 := hg 2 (by omega)
  have h3 := hg 3 (by omega); have h4 := hg 4 (by omega); have h5 := hg 5 (by omega)
  have h6 := hg 6 (by omega)
  have p1 : g 5 + n * g 6 < n * n := by nlinarith
  have p2 : g 4 + n * (g 5 + n * g 6) < n * (n * n) := by nlinarith
  have p3 : g 3 + n * (g 4 + n * (g 5 + n * g 6)) < n * (n * (n * n)) := by nlinarith
  have p4 : g 2 + n * (g 3 + n * (g 4 + n * (g 5 + n * g 6))) < n * (n * (n * (n * n))) := by nlinarith
  have p5 : g 1 + n * (g 2 + n * (g 3 + n * (g 4 + n * (g 5 + n * g 6)))) < n * (n * (n * (n * (n * n)))) := by nlinarith
  have p6 : pack7 n g < n * (n * (n * (n * (n * (n * n))))) := by unfold pack7; nlinarith
  have hpow : n ^ 7 = n * (n * (n * (n * (n * (n * n))))) := by ring
  omega

private lemma dig_pack7 {n : ℕ} {g : ℕ → ℕ} (hg : ∀ i < 7, g i < n) :
    dig n (pack7 n g) 1 = g 0 ∧ dig n (pack7 n g) 2 = g 1 ∧ dig n (pack7 n g) 3 = g 2 ∧
    dig n (pack7 n g) 4 = g 3 ∧ dig n (pack7 n g) 5 = g 4 ∧ dig n (pack7 n g) 6 = g 5 ∧
    dig n (pack7 n g) 7 = g 6 := by
  have h0 := hg 0 (by omega); have h1 := hg 1 (by omega); have h2 := hg 2 (by omega)
  have h3 := hg 3 (by omega); have h4 := hg 4 (by omega); have h5 := hg 5 (by omega)
  have h6 := hg 6 (by omega)
  have hn : 0 < n := by omega
  have d1 : pack7 n g / n = g 1 + n * (g 2 + n * (g 3 + n * (g 4 + n * (g 5 + n * g 6)))) := by
    unfold pack7; rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, Nat.zero_add]
  have d2 : pack7 n g / n ^ 2 = g 2 + n * (g 3 + n * (g 4 + n * (g 5 + n * g 6))) := by
    rw [show n ^ 2 = n * n by ring, ← Nat.div_div_eq_div_mul, d1,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h1, Nat.zero_add]
  have d3 : pack7 n g / n ^ 3 = g 3 + n * (g 4 + n * (g 5 + n * g 6)) := by
    rw [show n ^ 3 = n ^ 2 * n by ring, ← Nat.div_div_eq_div_mul, d2,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h2, Nat.zero_add]
  have d4 : pack7 n g / n ^ 4 = g 4 + n * (g 5 + n * g 6) := by
    rw [show n ^ 4 = n ^ 3 * n by ring, ← Nat.div_div_eq_div_mul, d3,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h3, Nat.zero_add]
  have d5 : pack7 n g / n ^ 5 = g 5 + n * g 6 := by
    rw [show n ^ 5 = n ^ 4 * n by ring, ← Nat.div_div_eq_div_mul, d4,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h4, Nat.zero_add]
  have d6 : pack7 n g / n ^ 6 = g 6 := by
    rw [show n ^ 6 = n ^ 5 * n by ring, ← Nat.div_div_eq_div_mul, d5,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h5, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dig pack7; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  · unfold dig; simp [d1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · unfold dig; simp [d2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · unfold dig; simp [d3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · unfold dig; simp [d4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
  · unfold dig; simp [d5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]
  · unfold dig; simp [d6, Nat.mod_eq_of_lt h6]

private lemma gadgetRules_testBit (n r m t : ℕ) (ht : t < n ^ r) :
    Nat.testBit (getRel (UniformTemplate.round n r m gadgetRules []) gadgetRules.length) t =
      !(gadgetItems.all (itemHolds n m t)) := by
  have hbase_len : (UniformTemplate.round n r m [Rule.eq 1 1] []).length = ([Rule.eq 1 1] : List Rule).length := by
    simp [UniformTemplate.round]
  obtain ⟨hblen, hbbit⟩ := eval_buildBody n r m t ht gadgetItems [Rule.eq 1 1] (by simp) hbase_len
  have hbase_bit : Nat.testBit (getRel (UniformTemplate.round n r m [Rule.eq 1 1] [])
      (UniformTemplate.round n r m [Rule.eq 1 1] []).length) t = true := by
    simp [UniformTemplate.round, evalRule, getRel, testBit_maskOf, ht]
  rw [hbase_bit, Bool.true_and] at hbbit
  set body := buildBody [Rule.eq 1 1] gadgetItems
  have hround : UniformTemplate.round n r m gadgetRules [] =
      UniformTemplate.round n r m body [] ++
        [(2 ^ (n ^ r) - 1) ^^^ getRel (UniformTemplate.round n r m body []) body.length] := by
    unfold gadgetRules buildRules UniformTemplate.round
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hglen : gadgetRules.length = (UniformTemplate.round n r m body []).length + 1 := by
    rw [hblen]; simp [gadgetRules, buildRules, body]
  rw [hround, hglen, getRel_append_end, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true ht, Bool.true_xor, ← hblen, hbbit]
private lemma inj7_of_pairs (g : ℕ → ℕ)
    (n01 : g 0 ≠ g 1) (n02 : g 0 ≠ g 2) (n03 : g 0 ≠ g 3) (n04 : g 0 ≠ g 4) (n05 : g 0 ≠ g 5) (n06 : g 0 ≠ g 6)
    (n12 : g 1 ≠ g 2) (n13 : g 1 ≠ g 3) (n14 : g 1 ≠ g 4) (n15 : g 1 ≠ g 5) (n16 : g 1 ≠ g 6)
    (n23 : g 2 ≠ g 3) (n24 : g 2 ≠ g 4) (n25 : g 2 ≠ g 5) (n26 : g 2 ≠ g 6)
    (n34 : g 3 ≠ g 4) (n35 : g 3 ≠ g 5) (n36 : g 3 ≠ g 6)
    (n45 : g 4 ≠ g 5) (n46 : g 4 ≠ g 6) (n56 : g 5 ≠ g 6) :
    ∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → g i ≠ g j := by
  intro i j hi hj hij
  interval_cases i <;> interval_cases j <;> first
    | exact absurd rfl hij
    | exact n01 | exact n02 | exact n03 | exact n04 | exact n05 | exact n06
    | exact n12 | exact n13 | exact n14 | exact n15 | exact n16
    | exact n23 | exact n24 | exact n25 | exact n26
    | exact n34 | exact n35 | exact n36 | exact n45 | exact n46 | exact n56
    | exact Ne.symm n01 | exact Ne.symm n02 | exact Ne.symm n03 | exact Ne.symm n04 | exact Ne.symm n05 | exact Ne.symm n06
    | exact Ne.symm n12 | exact Ne.symm n13 | exact Ne.symm n14 | exact Ne.symm n15 | exact Ne.symm n16
    | exact Ne.symm n23 | exact Ne.symm n24 | exact Ne.symm n25 | exact Ne.symm n26
    | exact Ne.symm n34 | exact Ne.symm n35 | exact Ne.symm n36 | exact Ne.symm n45 | exact Ne.symm n46 | exact Ne.symm n56

lemma main_proof :
∀ r : ℕ, 7 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 128 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        ¬ ∃ g : ℕ → ℕ, (∀ i : ℕ, i < 7 → g i < n) ∧ (∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → g i ≠ g j) ∧
          PEqualNP.UniformTemplate.adj m (g 1) (g 3) = true ∧ PEqualNP.UniformTemplate.adj m (g 2) (g 3) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 2) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 5) = true ∧ PEqualNP.UniformTemplate.adj m (g 1) (g 5) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 1) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 3) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 3) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 4) (g 5) = true) := by
  intro r hr
  refine ⟨gadgetRules, ?_, ?_, ?_⟩
  · simp only [WellFormed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    refine ⟨?_, ?_⟩
    · have hlen : 0 < gadgetRules.length := by rw [gadgetRules_len]; omega
      exact List.exists_mem_of_length_pos hlen
    · unfold gadgetRules buildRules
      set body := buildBody [Rule.eq 1 1] gadgetItems
      rw [wfAux_append]
      have hbwf : wfAux r (body ++ [Rule.not body.length]).length false 0 body = true := by
        apply buildBody_wf r (body ++ [Rule.not body.length]).length gadgetItems [Rule.eq 1 1] (by simp)
        · simp only [wfAux, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]; omega
        · intro it hit
          simp only [gadgetItems, List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega
      have hblen_pos : 1 ≤ body.length := buildBody_len_ge gadgetItems [Rule.eq 1 1]
      simp only [hbwf, Bool.true_and, Nat.zero_add, wfAux, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
      omega
  · rw [gadgetRules_len]; omega
  · intro n m hn
    have hnoprev : ∀ i : ℕ, Rule.prev i ∉ gadgetRules := by
      intro i hmem
      unfold gadgetRules buildRules at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact buildBody_no_prev gadgetItems [Rule.eq 1 1] (by intro j h; simp at h) i h1
      · simp at h2
    have hclk : 1 ≤ gadgetRules.length * n ^ r := by
      have hpow : 1 ≤ n ^ r := Nat.one_le_pow r n (by omega)
      rw [gadgetRules_len]; omega
    unfold answer
    rw [iter_eq_round_of_no_prev n r m gadgetRules hnoprev _ _ hclk]
    have hlt_rel : getRel (UniformTemplate.round n r m gadgetRules []) gadgetRules.length < 2 ^ (n ^ r) := by
      have hinit : ∀ x ∈ (gadgetRules.map fun _ => 0), x < 2 ^ (n ^ r) := by
        intro x hx; simp at hx; rcases hx with ⟨_, _, rfl⟩; exact Nat.two_pow_pos _
      rw [← iter_eq_round_of_no_prev n r m gadgetRules hnoprev 1 (gadgetRules.map fun _ => 0) (by omega)]
      exact getRel_lt_of_forall (Nat.two_pow_pos _) (iter_lt n r m gadgetRules 1 _ hinit) gadgetRules.length
    rw [beq_iff_eq, eq_two_pow_sub_one_iff hlt_rel]
    constructor
    · intro hall ⟨g, hglt, hginj, e13, e23, e04, e24, e05, e15, e06, e16, e34, e36, e45⟩
      let t := pack7 n g
      have ht7 : t < n ^ 7 := pack7_lt hglt
      have hpow : n ^ 7 ≤ n ^ r := Nat.pow_le_pow_right hn hr
      have ht : t < n ^ r := Nat.lt_of_lt_of_le ht7 hpow
      have htb := hall t ht
      rw [gadgetRules_testBit n r m t ht] at htb
      obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := dig_pack7 hglt
      have hall_items : gadgetItems.all (itemHolds n m t) = true := by
        simp only [gadgetItems, List.all_cons, List.all_nil, itemHolds, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true', beq_eq_false_iff_ne]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [t, d1, d3] using e13
        · simpa [t, d2, d3] using e23
        · simpa [t, d0, d4] using e04
        · simpa [t, d2, d4] using e24
        · simpa [t, d0, d5] using e05
        · simpa [t, d1, d5] using e15
        · simpa [t, d0, d6] using e06
        · simpa [t, d1, d6] using e16
        · simpa [t, d3, d4] using e34
        · simpa [t, d3, d6] using e36
        · simpa [t, d4, d5] using e45
        · rw [d0, d1]; exact hginj 0 1 (by omega) (by omega) (by omega)
        · rw [d0, d2]; exact hginj 0 2 (by omega) (by omega) (by omega)
        · rw [d0, d3]; exact hginj 0 3 (by omega) (by omega) (by omega)
        · rw [d1, d2]; exact hginj 1 2 (by omega) (by omega) (by omega)
        · rw [d1, d4]; exact hginj 1 4 (by omega) (by omega) (by omega)
        · rw [d2, d5]; exact hginj 2 5 (by omega) (by omega) (by omega)
        · rw [d2, d6]; exact hginj 2 6 (by omega) (by omega) (by omega)
        · rw [d3, d5]; exact hginj 3 5 (by omega) (by omega) (by omega)
        · rw [d4, d6]; exact hginj 4 6 (by omega) (by omega) (by omega)
        · rw [d5, d6]; exact hginj 5 6 (by omega) (by omega) (by omega)
      rw [hall_items] at htb
      cases htb
    · intro hno t ht
      rw [gadgetRules_testBit n r m t ht]
      by_contra hne
      have hall_items : gadgetItems.all (itemHolds n m t) = true := by
        cases h : gadgetItems.all (itemHolds n m t)
        · rw [h] at hne; exact absurd rfl hne
        · rfl
      simp only [gadgetItems, List.all_cons, List.all_nil, itemHolds, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at hall_items
      rcases hall_items with ⟨e13, e23, e04, e24, e05, e15, e06, e16, e34, e36, e45,
        n01, n02, n03, n12, n14, n25, n26, n35, n46, n56⟩
      let g : ℕ → ℕ := fun i => dig n t (i + 1)
      apply hno
      refine ⟨g, fun i _ => Nat.mod_lt _ (by omega), ?_,
        e13, e23, e04, e24, e05, e15, e06, e16, e34, e36, e45⟩
      exact inj7_of_pairs g n01 n02 n03 (adj_ne e04) (adj_ne e05) (adj_ne e06)
        n12 (adj_ne e13) n14 (adj_ne e15) (adj_ne e16)
        (adj_ne e23) (adj_ne e24) n25 n26
        (adj_ne e34) n35 (adj_ne e36) (adj_ne e45) n46 n56


end PEqualNP.Outside.L_lib_24816_aux

theorem PEqualNP.Outside.L_lib_24816 :
∀ r : ℕ, 7 ≤ r →
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed r false rules = true ∧ rules.length ≤ 128 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (PEqualNP.UniformTemplate.answer n r m rules = true ↔
        ¬ ∃ g : ℕ → ℕ, (∀ i : ℕ, i < 7 → g i < n) ∧ (∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → g i ≠ g j) ∧
          PEqualNP.UniformTemplate.adj m (g 1) (g 3) = true ∧ PEqualNP.UniformTemplate.adj m (g 2) (g 3) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 2) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 5) = true ∧ PEqualNP.UniformTemplate.adj m (g 1) (g 5) = true ∧ PEqualNP.UniformTemplate.adj m (g 0) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 1) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 3) (g 4) = true ∧ PEqualNP.UniformTemplate.adj m (g 3) (g 6) = true ∧ PEqualNP.UniformTemplate.adj m (g 4) (g 5) = true) :=
  PEqualNP.Outside.L_lib_24816_aux.main_proof
