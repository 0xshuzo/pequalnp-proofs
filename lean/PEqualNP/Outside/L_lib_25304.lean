import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25304_aux

open PEqualNP.UniformTemplate

theorem fold_bit (p : ℕ → Bool) (t : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) acc).testBit t
      = (acc.testBit t || (decide (t ∈ l) && p t)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hx : t = x
    · subst hx
      cases hp : p t <;> simp [hp, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hx' : x ≠ t := Ne.symm hx
      cases hp : p x <;> simp [hp, hx, hx', Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf; rw [fold_bit]; simp

theorem maskOf_false (N : ℕ) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t; rw [testBit_maskOf]; simp

theorem maskOf_and (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> simp

theorem maskOf_or (N : ℕ) (p q : ℕ → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> simp

theorem maskOf_not (N : ℕ) (p : ℕ → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_full (N : ℕ) (p : ℕ → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]; constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [testBit_maskOf, Nat.testBit_two_pow_sub_one] at this
    simpa [ht] using this
  · intro h; apply Nat.eq_of_testBit_eq; intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

def gp (cur : List (ℕ → Bool)) (i : ℕ) : ℕ → Bool := cur.getD (i - 1) (fun _ => false)

def semRule (n r m : ℕ) (cur : List (ℕ → Bool)) : Rule → (ℕ → Bool)
  | .E a b => fun t => adj m (dig n t a) (dig n t b)
  | .eq a b => fun t => dig n t a == dig n t b
  | .lt a b => fun t => decide (dig n t a < dig n t b)
  | .and i k => fun t => gp cur i t && gp cur k t
  | .or i k => fun t => gp cur i t || gp cur k t
  | .not i => fun t => !gp cur i t
  | .ex a i => fun t => (List.range n).any fun v => decide (setDig n t a v < n ^ r) && gp cur i (setDig n t a v)
  | .prev _ => fun _ => false

def semRound (n r m : ℕ) (rules : List Rule) : List (ℕ → Bool) :=
  rules.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) []

def NoPrev (rules : List Rule) : Prop := ∀ i, Rule.prev i ∉ rules

theorem getRel_map (n r : ℕ) (cur : List (ℕ → Bool)) (i : ℕ) :
    getRel (cur.map (maskOf (n ^ r))) i = maskOf (n ^ r) (gp cur i) := by
  unfold getRel gp
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cur[i - 1]? <;> simp [maskOf_false]

theorem evalRule_sem (n r m : ℕ) (prv : List ℕ) (cur : List (ℕ → Bool)) (rl : Rule)
    (h : ∀ i, rl ≠ Rule.prev i) :
    evalRule n r m prv (cur.map (maskOf (n ^ r))) rl = maskOf (n ^ r) (semRule n r m cur rl) := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and i k => simp only [evalRule, semRule, getRel_map, maskOf_and]
  | or i k => simp only [evalRule, semRule, getRel_map, maskOf_or]
  | not i => simp only [evalRule, semRule, getRel_map, maskOf_not]
  | ex a i => simp only [evalRule, semRule, getRel_map, testBit_maskOf]
  | prev i => exact absurd rfl (h i)

theorem round_sem (n r m : ℕ) (prv : List ℕ) : ∀ (rules : List Rule) (cur : List (ℕ → Bool)), NoPrev rules →
    rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) (cur.map (maskOf (n ^ r))) =
      (rules.foldl (fun c rl => c ++ [semRule n r m c rl]) cur).map (maskOf (n ^ r))
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    rw [List.foldl_cons, List.foldl_cons,
      evalRule_sem n r m prv cur rl (fun i hi => h i (by simp [hi]))]
    have e : cur.map (maskOf (n ^ r)) ++ [maskOf (n ^ r) (semRule n r m cur rl)] =
        (cur ++ [semRule n r m cur rl]).map (maskOf (n ^ r)) := by simp
    rw [e]
    exact round_sem n r m prv rest _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem round_eq (n r m : ℕ) (prv : List ℕ) (rules : List Rule) (h : NoPrev rules) :
    PEqualNP.UniformTemplate.round n r m rules prv = (semRound n r m rules).map (maskOf (n ^ r)) := by
  unfold PEqualNP.UniformTemplate.round semRound
  have := round_sem n r m prv rules [] h
  simpa using this

theorem iter_eq (n r m : ℕ) (rules : List Rule) (h : NoPrev rules) :
    ∀ k s, iter n r m rules (k + 1) s = (semRound n r m rules).map (maskOf (n ^ r))
  | 0, s => round_eq n r m s rules h
  | k + 1, s => iter_eq n r m rules h k (PEqualNP.UniformTemplate.round n r m rules s)

theorem clock_pos (n r : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) :
    ∃ k, rules.length * n ^ r = k + 1 := by
  have h1 : 0 < rules.length := List.length_pos_of_ne_nil hne
  have h2 : 0 < n ^ r := pow_pos hn r
  exact ⟨rules.length * n ^ r - 1, by have := Nat.mul_pos h1 h2; omega⟩

theorem answer_iff (n r m : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) (h : NoPrev rules) :
    answer n r m rules = true ↔ ∀ t, t < n ^ r → gp (semRound n r m rules) rules.length t = true := by
  obtain ⟨k, hk⟩ := clock_pos n r rules hn hne
  simp only [answer]
  rw [hk, iter_eq n r m rules h, getRel_map, maskOf_full]

theorem steady (n r m : ℕ) (rules : List Rule) (hn : 1 ≤ n) (hne : rules ≠ []) (h : NoPrev rules) :
    ∀ k : ℕ, rules.length * n ^ r ≤ k →
      (getRel (iter n r m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) =
        answer n r m rules := by
  intro k hk
  obtain ⟨j, hj⟩ := clock_pos n r rules hn hne
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [answer]
  rw [hj, iter_eq n r m rules h, iter_eq n r m rules h]

theorem dig_decomp (n t a : ℕ) :
    t = t % n ^ (a - 1) + n ^ (a - 1) * (dig n t a + n * (t / (n ^ (a - 1) * n))) := by
  unfold dig
  have h1 := Nat.mod_add_div t (n ^ (a - 1))
  have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
  rw [Nat.div_div_eq_div_mul] at h2
  rw [h2]; exact h1.symm

theorem setDig_eq (n t a v : ℕ) :
    setDig n t a v = t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / (n ^ (a - 1) * n))) := by
  have hd := dig_decomp n t a
  unfold setDig
  generalize t % n ^ (a - 1) = lo at hd ⊢
  generalize t / (n ^ (a - 1) * n) = hi at hd ⊢
  generalize dig n t a = d at hd ⊢
  generalize n ^ (a - 1) = p at hd ⊢
  have e1 : p * (d + n * hi) = d * p + p * (n * hi) := by ring
  have e2 : p * (v + n * hi) = v * p + p * (n * hi) := by ring
  rw [e2]; rw [e1] at hd; omega

theorem dig_split_self (n a lo v hi : ℕ) (hn : 1 ≤ n) (hlo : lo < n ^ (a - 1)) (hv : v < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) a = v := by
  unfold dig
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hv]

theorem dig_split_ne (n a b lo v v' hi : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a)
    (hlo : lo < n ^ (a - 1)) (hv : v < n) (hv' : v' < n) :
    dig n (lo + n ^ (a - 1) * (v + n * hi)) b = dig n (lo + n ^ (a - 1) * (v' + n * hi)) b := by
  unfold dig
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have ep : n ^ (a - 1) = n ^ (b - 1) * (n * n ^ (a - 1 - b)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp : 0 < n ^ (b - 1) := pow_pos hn _
    have e : ∀ w, lo + n ^ (a - 1) * (w + n * hi) = lo + n ^ (b - 1) * (n * (n ^ (a - 1 - b) * (w + n * hi))) := by
      intro w; rw [ep]; ring
    rw [e v, e v', Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  · have ep : n ^ (b - 1) = n ^ (a - 1) * n * n ^ (b - 1 - a) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have key : ∀ w, w < n → (lo + n ^ (a - 1) * (w + n * hi)) / (n ^ (a - 1) * n) = hi := by
      intro w hw
      have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos (pow_pos hn _) hn
      have e : lo + n ^ (a - 1) * (w + n * hi) = (lo + n ^ (a - 1) * w) + (n ^ (a - 1) * n) * hi := by ring
      rw [e, Nat.add_mul_div_left _ _ hpn, Nat.div_eq_of_lt, zero_add]
      calc lo + n ^ (a - 1) * w < n ^ (a - 1) + n ^ (a - 1) * w := by omega
        _ = n ^ (a - 1) * (w + 1) := by ring
        _ ≤ n ^ (a - 1) * n := Nat.mul_le_mul_left _ hw
    rw [ep, ← Nat.div_div_eq_div_mul, key v hv, ← Nat.div_div_eq_div_mul, key v' hv']

theorem dig_setDig_self (n t a v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t a v) a = v := by
  rw [setDig_eq n t a v]
  exact dig_split_self n a _ v _ hn (Nat.mod_lt _ (pow_pos hn _)) hv

theorem dig_lt (n t a : ℕ) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ hn

theorem dig_setDig_ne (n t a b v : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≠ a) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  rw [setDig_eq n t a v]
  conv_rhs => rw [dig_decomp n t a]
  exact dig_split_ne n a b _ v _ _ hn ha hb hab (Nat.mod_lt _ (pow_pos hn _)) hv (dig_lt n t a hn)

theorem setDig_lt (n t a v r : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (har : a ≤ r) (hv : v < n) (ht : t < n ^ r) :
    setDig n t a v < n ^ r := by
  rw [setDig_eq n t a v]
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hr : n ^ r = n ^ (a - 1) * n * n ^ (r - a) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hpn : 0 < n ^ (a - 1) * n := Nat.mul_pos hp hn
  have hhi : t / (n ^ (a - 1) * n) < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul hpn]; rw [hr] at ht; simpa [Nat.mul_comm] using ht
  have hmod := Nat.mod_lt t hp
  generalize t / (n ^ (a - 1) * n) = hi at hhi ⊢
  generalize t % n ^ (a - 1) = lo at hmod ⊢
  rw [hr]
  generalize n ^ (a - 1) = p at hp hpn hmod ⊢
  calc lo + p * (v + n * hi) < p + p * (v + n * hi) := by omega
    _ = p * (v + 1) + p * n * hi := by ring
    _ ≤ p * n + p * n * hi := by
      have : p * (v + 1) ≤ p * n := Nat.mul_le_mul_left p hv
      omega
    _ = p * n * (hi + 1) := by ring
    _ ≤ p * n * n ^ (r - a) := Nat.mul_le_mul_left _ hhi


theorem round_app (n r m : ℕ) (A C : List Rule) (prv : List ℕ) :
    PEqualNP.UniformTemplate.round n r m (A ++ C) prv =
      C.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl])
        (PEqualNP.UniformTemplate.round n r m A prv) := by
  unfold PEqualNP.UniformTemplate.round
  rw [List.foldl_append]

theorem fold_ext (n r m : ℕ) (prv : List ℕ) : ∀ (B : List Rule) (cur : List ℕ),
    ∃ ext, B.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur = cur ++ ext ∧
      ext.length = B.length
  | [], cur => ⟨[], by simp, rfl⟩
  | b :: B, cur => by
    obtain ⟨ext, h1, h2⟩ := fold_ext n r m prv B (cur ++ [evalRule n r m prv cur b])
    refine ⟨[evalRule n r m prv cur b] ++ ext, ?_, by simp [h2]⟩
    rw [List.foldl_cons, h1, List.append_assoc]

theorem round_length (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length := by
  obtain ⟨ext, h1, h2⟩ := fold_ext n r m prv rules []
  unfold PEqualNP.UniformTemplate.round
  rw [h1, List.nil_append, h2]

theorem round_split (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    ∃ ext, PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv =
      PEqualNP.UniformTemplate.round n r m A prv ++
        (evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl :: ext) := by
  obtain ⟨ext, h1, -⟩ := fold_ext n r m prv B (PEqualNP.UniformTemplate.round n r m A prv ++
    [evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl])
  refine ⟨ext, ?_⟩
  rw [round_app, List.foldl_cons, h1]
  simp

theorem getRel_app_left (l l' : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ l.length) :
    getRel (l ++ l') i = getRel l i := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

theorem getRel_mid (l l' : List ℕ) (e : ℕ) : getRel (l ++ e :: l') (l.length + 1) = e := by
  simp [getRel, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getRel_round_mid (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv) (A.length + 1) =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h]
  have := getRel_mid (PEqualNP.UniformTemplate.round n r m A prv) ext
    (evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl)
  rwa [round_length] at this

theorem round_take (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) :
    (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv).take A.length =
      PEqualNP.UniformTemplate.round n r m A prv := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h, ← round_length n r m A prv]
  simp

theorem getRel_round_left (n r m : ℕ) (A B : List Rule) (rl : Rule) (prv : List ℕ) (i : ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ A.length) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ rl :: B) prv) i =
      getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
  obtain ⟨ext, h⟩ := round_split n r m A B rl prv
  rw [h, getRel_app_left _ _ i hi1 (by rw [round_length]; exact hi)]

theorem getRel_zeros (l : List Rule) (i : ℕ) : getRel (l.map fun _ => (0 : ℕ)) i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i - 1]? <;> rfl

theorem iter_succ' (n r m : ℕ) (rules : List Rule) : ∀ k s,
    iter n r m rules (k + 1) s = PEqualNP.UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_succ' n r m rules k (PEqualNP.UniformTemplate.round n r m rules s)

theorem evalRule_prv (n r m : ℕ) (prv prv' cur : List ℕ) (rl : Rule)
    (h : ∀ i, rl = Rule.prev i → getRel prv i = getRel prv' i) :
    evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
  cases rl <;> first | rfl | exact h _ rfl

theorem fold_prv (n r m : ℕ) (prv prv' : List ℕ) : ∀ (rules : List Rule) (cur : List ℕ),
    (∀ i, Rule.prev i ∈ rules → getRel prv i = getRel prv' i) →
    rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur =
      rules.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur
  | [], _, _ => rfl
  | rl :: rest, cur, h => by
    simp only [List.foldl_cons]
    rw [evalRule_prv n r m prv prv' cur rl (fun i hi => h i (by subst hi; simp))]
    exact fold_prv n r m prv prv' rest _ (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  have : ¬ i < N := by omega
  simp [this]

theorem getRel_lt (l : List ℕ) (B i : ℕ) (hB : 0 < B) (h : ∀ x ∈ l, x < B) : getRel l i < B := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i - 1]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (rl : Rule)
    (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) (hc : ∀ i, getRel cur i < 2 ^ (n ^ r)) :
    evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (hc k)
  | or i k => exact Nat.or_lt_two_pow (hc i) (hc k)
  | not i => exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n ^ r); omega) (hc i)
  | ex a i => exact maskOf_lt _ _
  | prev i => exact hp i

theorem fold_lt (n r m : ℕ) (prv : List ℕ) (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) :
    ∀ (rules : List Rule) (cur : List ℕ), (∀ x ∈ cur, x < 2 ^ (n ^ r)) →
      ∀ x ∈ rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur, x < 2 ^ (n ^ r)
  | [], _, hc => hc
  | rl :: rest, cur, hc => by
    simp only [List.foldl_cons]
    apply fold_lt n r m prv hp rest
    intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hc x hx
    · exact evalRule_lt n r m prv cur rl hp (fun i => getRel_lt cur _ i (Nat.two_pow_pos _) hc)

theorem round_lt (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (hp : ∀ i, getRel prv i < 2 ^ (n ^ r)) :
    ∀ i, getRel (PEqualNP.UniformTemplate.round n r m rules prv) i < 2 ^ (n ^ r) :=
  fun i => getRel_lt _ _ i (Nat.two_pow_pos _) (fold_lt n r m prv hp rules [] (by simp))

theorem iter_lt (n r m : ℕ) (rules : List Rule) : ∀ k s, (∀ i, getRel s i < 2 ^ (n ^ r)) →
    ∀ i, getRel (iter n r m rules k s) i < 2 ^ (n ^ r)
  | 0, _, h => h
  | k + 1, s, h => iter_lt n r m rules k _ (round_lt n r m rules s h)

theorem full_iff (N w : ℕ) (hw : w < 2 ^ N) : w = 2 ^ N - 1 ↔ ∀ t, t < N → Nat.testBit w t = true := by
  constructor
  · rintro rfl t ht
    rw [Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · rw [h i hi]; simp [hi]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [hi]

theorem getRel_snoc (l : List ℕ) (e i : ℕ) :
    getRel (l ++ [e]) i = if i - 1 < l.length then getRel l i else if i - 1 = l.length then e else 0 := by
  unfold getRel
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega), h2, Nat.sub_self]
    try rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)]
    try rfl

theorem evalRule_mono (n r m : ℕ) (prv prv' cur cur' : List ℕ) (rl : Rule)
    (hnot : ∀ i, rl ≠ Rule.not i)
    (hp : ∀ i t, (getRel prv i).testBit t = true → (getRel prv' i).testBit t = true)
    (hc : ∀ i t, (getRel cur i).testBit t = true → (getRel cur' i).testBit t = true) :
    ∀ t, (evalRule n r m prv cur rl).testBit t = true → (evalRule n r m prv' cur' rl).testBit t = true := by
  intro t
  cases rl with
  | E a b => exact id
  | eq a b => exact id
  | lt a b => exact id
  | and i k =>
    simp only [evalRule, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨hc i t h.1, hc k t h.2⟩
  | or i k =>
    simp only [evalRule, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (hc i t h)) (fun h => Or.inr (hc k t h))
  | not i => exact absurd rfl (hnot i)
  | ex a i =>
    simp only [evalRule, testBit_maskOf, Bool.and_eq_true, List.any_eq_true]
    rintro ⟨h1, v, hv, h2⟩
    exact ⟨h1, v, hv, hc i _ h2⟩
  | prev i => exact hp i t

theorem snoc_mono (l l' : List ℕ) (e e' : ℕ) (hlen : l.length = l'.length)
    (hl : ∀ i t, (getRel l i).testBit t = true → (getRel l' i).testBit t = true)
    (he : ∀ t, e.testBit t = true → e'.testBit t = true) :
    ∀ i t, (getRel (l ++ [e]) i).testBit t = true → (getRel (l' ++ [e']) i).testBit t = true := by
  intro i t
  rw [getRel_snoc, getRel_snoc, ← hlen]
  split_ifs
  · exact hl i t
  · exact he t
  · exact id

theorem fold_mono (n r m : ℕ) (prv prv' : List ℕ)
    (hp : ∀ i t, (getRel prv i).testBit t = true → (getRel prv' i).testBit t = true) :
    ∀ (rules : List Rule) (cur cur' : List ℕ), (∀ i, Rule.not i ∉ rules) → cur.length = cur'.length →
      (∀ i t, (getRel cur i).testBit t = true → (getRel cur' i).testBit t = true) →
      ∀ i t, (getRel (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur) i).testBit t = true →
        (getRel (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv' cur rl]) cur') i).testBit t = true
  | [], _, _, _, _, hc => hc
  | rl :: rest, cur, cur', hn, hlen, hc => by
    simp only [List.foldl_cons]
    apply fold_mono n r m prv prv' hp rest
    · intro i hi; exact hn i (List.mem_cons_of_mem _ hi)
    · simp [hlen]
    · apply snoc_mono _ _ _ _ hlen hc
      apply evalRule_mono n r m prv prv' cur cur' rl _ hp hc
      intro i he; subst he; exact hn i (by simp)

theorem iter_mono (n r m : ℕ) (rules : List Rule) (hn : ∀ j, Rule.not j ∉ rules) :
    ∀ k i t, (getRel (iter n r m rules k (rules.map fun _ => 0)) i).testBit t = true →
      (getRel (iter n r m rules (k + 1) (rules.map fun _ => 0)) i).testBit t = true
  | 0, i, t, h => by
    have h0 : getRel (iter n r m rules 0 (rules.map fun _ => 0)) i = 0 := getRel_zeros rules i
    rw [h0] at h; simp at h
  | k + 1, i, t, h => by
    rw [iter_succ'] at h ⊢
    exact fold_mono n r m _ _ (iter_mono n r m rules hn k) rules [] [] hn rfl (fun i t h => h) i t h

theorem pairIdx_lt (n u v : ℕ) (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    pairIdx u v < n * (n - 1) / 2 := by
  have key : ∀ lo hi, lo < hi → hi < n → hi * (hi - 1) / 2 + lo < n * (n - 1) / 2 := by
    intro lo hi h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, hi = k + 1 := ⟨hi - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e1 : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
      have : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
      rw [this, Nat.add_mul_div_right _ _ (by norm_num)]
    have e2 : (k + 2) * (k + 1) / 2 ≤ (j + 1) * j / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  exact key (min u v) (max u v) (by omega) (by omega)

theorem wf_app (r d : ℕ) (o : Bool) : ∀ (A rest : List Rule) (j : ℕ),
    wfAux r d o j (A ++ rest) = (wfAux r d o j A && wfAux r d o (j + A.length) rest)
  | [], rest, j => by simp [wfAux]
  | a :: A, rest, j => by
    rw [List.cons_append]
    simp only [wfAux]
    rw [wf_app r d o A rest (j + 1), Bool.and_assoc, List.length_cons,
      show j + 1 + A.length = j + (A.length + 1) by omega]

theorem wf_at (r : ℕ) (o : Bool) (A B : List Rule) (rl : Rule)
    (h : WellFormed r o (A ++ rl :: B) = true) :
    wfAux r (A ++ rl :: B).length o A.length (rl :: B) = true := by
  unfold WellFormed at h
  rw [Bool.and_eq_true, wf_app, Bool.and_eq_true, zero_add] at h
  exact h.2.2

theorem d11 (n t a : ℕ) (hn : 1 ≤ n) (ha : a < n) : dig n (setDig n t 1 a) 1 = a :=
  dig_setDig_self n t 1 a hn ha
theorem d12 (n t a : ℕ) (hn : 1 ≤ n) (ha : a < n) : dig n (setDig n t 1 a) 2 = dig n t 2 :=
  dig_setDig_ne n t 1 2 a hn (by norm_num) (by norm_num) (by norm_num) ha
theorem d21 (n t a : ℕ) (hn : 1 ≤ n) (ha : a < n) : dig n (setDig n t 2 a) 1 = dig n t 1 :=
  dig_setDig_ne n t 2 1 a hn (by norm_num) (by norm_num) (by norm_num) ha
theorem d22 (n t a : ℕ) (hn : 1 ≤ n) (ha : a < n) : dig n (setDig n t 2 a) 2 = a :=
  dig_setDig_self n t 2 a hn ha

theorem any_ex2 (n t a : ℕ) (f : ℕ → Bool) (hn : 1 ≤ n) (ha : 1 ≤ a) (ha2 : a ≤ 2) (ht : t < n ^ 2) :
    ((List.range n).any fun v => decide (setDig n t a v < n ^ 2) && f (setDig n t a v)) = true ↔
      ∃ v, v < n ∧ f (setDig n t a v) = true := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, -, h⟩; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, setDig_lt n t a v 2 hn ha ha2 hv ht, h⟩


def refsOK (i : ℕ) : Rule → Bool
  | .and a b => decide (1 ≤ a ∧ a < i ∧ 1 ≤ b ∧ b < i)
  | .or a b => decide (1 ≤ a ∧ a < i ∧ 1 ≤ b ∧ b < i)
  | .not a => decide (1 ≤ a ∧ a < i)
  | .ex _ a => decide (1 ≤ a ∧ a < i)
  | _ => true

theorem semFold_ext (n r m : ℕ) : ∀ (l : List Rule) (c : List (ℕ → Bool)),
    ∃ ext, l.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) c = c ++ ext
  | [], c => ⟨[], by simp⟩
  | x :: xs, c => by
    obtain ⟨e, he⟩ := semFold_ext n r m xs (c ++ [semRule n r m c x])
    exact ⟨[semRule n r m c x] ++ e, by rw [List.foldl_cons, he, List.append_assoc]⟩

theorem semFold_length (n r m : ℕ) : ∀ (l : List Rule) (c : List (ℕ → Bool)),
    (l.foldl (fun cur rl => cur ++ [semRule n r m cur rl]) c).length = c.length + l.length
  | [], c => by simp
  | x :: xs, c => by
    rw [List.foldl_cons, semFold_length n r m xs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem semRule_congr (n r m i : ℕ) (c1 c2 : List (ℕ → Bool))
    (hc : ∀ j, 1 ≤ j → j < i → gp c1 j = gp c2 j) (rl : Rule) (hr : refsOK i rl = true) :
    semRule n r m c1 rl = semRule n r m c2 rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | or a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | not a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2]
  | ex d a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [semRule, hc a hr.1 hr.2]
  | prev a => rfl

theorem semRound_mid (n r m : ℕ) (A B : List Rule) (rl : Rule) :
    ∃ e, semRound n r m (A ++ rl :: B) = semRound n r m A ++ [semRule n r m (semRound n r m A) rl] ++ e := by
  obtain ⟨e, he⟩ := semFold_ext n r m B (semRound n r m A ++ [semRule n r m (semRound n r m A) rl])
  refine ⟨e, ?_⟩
  rw [← he]
  unfold semRound
  simp only [List.foldl_append, List.foldl_cons]

theorem gp_step (n r m : ℕ) (rules : List Rule) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ rules.length)
    (rl : Rule) (hrl : rules.getD (i - 1) (Rule.prev 0) = rl) (hr : refsOK i rl = true) :
    gp (semRound n r m rules) i = semRule n r m (semRound n r m rules) rl := by
  have hlt : i - 1 < rules.length := by omega
  have hsplit : rules = rules.take (i - 1) ++ rl :: rules.drop i := by
    have h1 := List.take_append_drop (i - 1) rules
    have h2 : rules.drop (i - 1) = rules[i - 1] :: rules.drop (i - 1 + 1) := List.drop_eq_getElem_cons hlt
    have h3 : rules[i - 1] = rl := by
      rw [← hrl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have h4 : i - 1 + 1 = i := by omega
    rw [h2, h3, h4] at h1
    exact h1.symm
  obtain ⟨e, he⟩ := semRound_mid n r m (rules.take (i - 1)) (rules.drop i) rl
  rw [← hsplit] at he
  have hPlen : (semRound n r m (rules.take (i - 1))).length = i - 1 := by
    unfold semRound
    rw [semFold_length]; simp; omega
  have hagree : ∀ j, 1 ≤ j → j < i →
      gp (semRound n r m (rules.take (i - 1))) j = gp (semRound n r m rules) j := by
    intro j hj1 hj
    have hj' : j - 1 < (semRound n r m (rules.take (i - 1))).length := by omega
    rw [he]
    unfold gp
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left hj']
  have hcong := semRule_congr n r m i _ _ hagree rl hr
  rw [← hcong, he]
  have hle : (semRound n r m (rules.take (i - 1))).length ≤ i - 1 := by omega
  unfold gp
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hle, hPlen]
  simp

theorem evalRule_congr (n r m i : ℕ) (prv c1 c2 : List ℕ)
    (hc : ∀ j, 1 ≤ j → j < i → getRel c1 j = getRel c2 j) (rl : Rule) (hr : refsOK i rl = true) :
    evalRule n r m prv c1 rl = evalRule n r m prv c2 rl := by
  cases rl with
  | E a b => rfl
  | eq a b => rfl
  | lt a b => rfl
  | and a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | or a b =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2.1, hc b hr.2.2.1 hr.2.2.2]
  | not a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2]
  | ex d a =>
    simp only [refsOK, decide_eq_true_eq] at hr
    simp only [evalRule, hc a hr.1 hr.2]
  | prev a => rfl

theorem getRel_step (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ rules.length) (rl : Rule) (hrl : rules.getD (i - 1) (Rule.prev 0) = rl)
    (hr : refsOK i rl = true) :
    getRel (PEqualNP.UniformTemplate.round n r m rules prv) i =
      evalRule n r m prv (PEqualNP.UniformTemplate.round n r m rules prv) rl := by
  have hlt : i - 1 < rules.length := by omega
  have hsplit : rules = rules.take (i - 1) ++ rl :: rules.drop i := by
    have h1 := List.take_append_drop (i - 1) rules
    have h2 : rules.drop (i - 1) = rules[i - 1] :: rules.drop (i - 1 + 1) := List.drop_eq_getElem_cons hlt
    have h3 : rules[i - 1] = rl := by
      rw [← hrl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have h4 : i - 1 + 1 = i := by omega
    rw [h2, h3, h4] at h1
    exact h1.symm
  have hAlen : (rules.take (i - 1)).length = i - 1 := by simp; omega
  have hagree : ∀ j, 1 ≤ j → j < i →
      getRel (PEqualNP.UniformTemplate.round n r m (rules.take (i - 1)) prv) j =
        getRel (PEqualNP.UniformTemplate.round n r m rules prv) j := by
    intro j hj1 hj
    conv_rhs => rw [hsplit]
    rw [getRel_round_left n r m (rules.take (i - 1)) (rules.drop i) rl prv j hj1 (by rw [hAlen]; omega)]
  rw [← evalRule_congr n r m i prv _ _ hagree rl hr]
  conv_lhs => rw [hsplit]
  have := getRel_round_mid n r m (rules.take (i - 1)) (rules.drop i) rl prv
  rw [hAlen, Nat.sub_add_cancel hi1] at this
  exact this

theorem getRel_round_prefix (n r m : ℕ) (A C : List Rule) (prv : List ℕ) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ A.length) :
    getRel (PEqualNP.UniformTemplate.round n r m (A ++ C) prv) i =
      getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
  rw [round_app]
  obtain ⟨ext, h1, _⟩ := fold_ext n r m prv C (PEqualNP.UniformTemplate.round n r m A prv)
  rw [h1, getRel_app_left (PEqualNP.UniformTemplate.round n r m A prv) ext i hi1 (by rw [round_length]; exact hi)]

section tbits
variable (n r m : ℕ) (rules : List Rule) (prv : List ℕ) (j : ℕ)

theorem tb_and (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.and a b) (hr : refsOK j (Rule.and a b) = true) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      ((getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t &&
        (getRel (PEqualNP.UniformTemplate.round n r m rules prv) b).testBit t) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, Nat.testBit_and]

theorem tb_or (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.or a b) (hr : refsOK j (Rule.or a b) = true) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      ((getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t ||
        (getRel (PEqualNP.UniformTemplate.round n r m rules prv) b).testBit t) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, Nat.testBit_or]

theorem tb_not (a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.not a) (hr : refsOK j (Rule.not a) = true) (t : ℕ)
    (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t =
      !(getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit t := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp [evalRule, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ht]

theorem tb_prev (a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.prev a) (t : ℕ) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = (getRel prv a).testBit t := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  rfl

theorem tb_E (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.E a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = adj m (dig n t a) (dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_eq (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.eq a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = (dig n t a == dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_lt (a b : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.lt a b) (t : ℕ) (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = decide (dig n t a < dig n t b) := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl rfl]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and]

theorem tb_ex (d a : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ rules.length)
    (hrl : rules.getD (j - 1) (Rule.prev 0) = Rule.ex d a) (hr : refsOK j (Rule.ex d a) = true) (t : ℕ)
    (ht : t < n ^ r) :
    (getRel (PEqualNP.UniformTemplate.round n r m rules prv) j).testBit t = true ↔
      ∃ v, v < n ∧ (getRel (PEqualNP.UniformTemplate.round n r m rules prv) a).testBit (setDig n t d v) = true := by
  rw [getRel_step n r m rules prv j hj1 hj _ hrl hr]
  simp only [evalRule, testBit_maskOf, ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]

end tbits

theorem bnot_iff (x : Bool) : ((!x) = true) ↔ ¬ (x = true) := by cases x <;> simp

theorem digs_iff (n : ℕ) (hn : 1 ≤ n) : ∀ r K : ℕ,
    (∀ a, a < r → (K / n ^ a) % n = n - 1) ↔ n ^ r ∣ K + 1 := by
  intro r
  induction r with
  | zero => intro K; simp
  | succ r ih =>
    intro K
    have e1 : (∀ a, a < r + 1 → (K / n ^ a) % n = n - 1) ↔
        K % n = n - 1 ∧ ∀ a, a < r → (K / n / n ^ a) % n = n - 1 := by
      constructor
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun a ha => ?_⟩
        have := h (a + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      · rintro ⟨h0, h⟩ a ha
        rcases a with _ | a
        · simpa using h0
        · rw [pow_succ', ← Nat.div_div_eq_div_mul]
          exact h a (by omega)
    rw [e1, ih (K / n)]
    have hK : K + 1 = n * (K / n) + (K % n + 1) := by
      have := Nat.div_add_mod K n
      omega
    have hn1 : n - 1 + 1 = n := by omega
    constructor
    · rintro ⟨h0, d, hd⟩
      refine ⟨d, ?_⟩
      rw [hK, h0, pow_succ', mul_assoc, ← hd, hn1]
      ring
    · intro hdiv
      have hmod : K % n = n - 1 := by
        have h1 : n ∣ K + 1 := Dvd.dvd.trans (dvd_pow_self n (by omega)) hdiv
        have h2 := Nat.mod_lt K (by omega : n > 0)
        rw [hK] at h1
        have h3 : n ∣ K % n + 1 := (Nat.dvd_add_right (dvd_mul_right n _)).mp h1
        have h4 := Nat.le_of_dvd (by omega) h3
        omega
      refine ⟨hmod, ?_⟩
      have e2 : K + 1 = n * (K / n + 1) := by
        rw [hK, hmod, hn1]
        ring
      rw [e2, pow_succ'] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv

abbrev P23 : List Rule := [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2,
  Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12,
  Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19,
  Rule.and 18 1, Rule.or 20 21, Rule.or 4 22]

abbrev Q18 : List Rule := [Rule.prev 41, Rule.not 24, Rule.ex 1 25, Rule.not 26, Rule.and 6 24, Rule.ex 1 28,
  Rule.not 29, Rule.and 2 30, Rule.ex 2 31, Rule.not 32, Rule.or 24 33, Rule.and 34 26, Rule.and 1 10,
  Rule.not 36, Rule.and 24 37, Rule.and 35 36, Rule.or 38 39, Rule.or 4 40]

theorem fc0 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (S : ℕ → Bool)
    (hS : ∀ t, t < n ^ 2 → ((getRel prv 23).testBit t = true ↔ S (dig n t 1) = true)) :
    (∀ t, t < n ^ 2 → (getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 1).testBit t = true) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 2).testBit t = true ↔ dig n t 2 < dig n t 1)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 4).testBit t = true ↔ dig n t 1 = 0)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 6).testBit t = true ↔ dig n t 1 = dig n t 2)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 10).testBit t = true ↔ ∀ u, u < n → S u = true)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 23).testBit t = true ↔
      dig n t 1 = 0 ∨ ((S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false))) := by
  have b1 : ∀ t, t < n ^ 2 → (getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 1).testBit t = true := by
    intro t ht
    rw [tb_eq n 2 m P23 prv 1 1 1 (by decide) (by decide) rfl t ht]
    simp
  have b2 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 2).testBit t = true ↔ dig n t 2 < dig n t 1) := by
    intro t ht
    rw [tb_lt n 2 m P23 prv 2 2 1 (by decide) (by decide) rfl t ht]
    simp
  have b3 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 3).testBit t = true ↔ 0 < dig n t 1) := by
    intro t ht
    rw [tb_ex n 2 m P23 prv 3 2 2 (by decide) (by decide) rfl rfl t ht]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [b2 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d22 n t v hn hv, d21 n t v hn hv] at h
      omega
    · intro h
      have h0 : 0 < n := by omega
      refine ⟨0, h0, ?_⟩
      rw [b2 _ (setDig_lt n t 2 0 2 hn (by norm_num) le_rfl h0 ht), d22 n t 0 hn h0, d21 n t 0 hn h0]
      exact h
  have b4 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 4).testBit t = true ↔ dig n t 1 = 0) := by
    intro t ht
    rw [tb_not n 2 m P23 prv 4 3 (by decide) (by decide) rfl rfl t ht, bnot_iff, b3 t ht]
    constructor <;> intro h <;> omega
  have b6 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 6).testBit t = true ↔ dig n t 1 = dig n t 2) := by
    intro t ht
    rw [tb_eq n 2 m P23 prv 6 1 2 (by decide) (by decide) rfl t ht]
    simp

  have b7 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 7).testBit t = true ↔ S (dig n t 1) = true) := by
    intro t ht
    rw [tb_prev n 2 m P23 prv 7 23 (by decide) (by decide) rfl t]
    exact hS t ht
  have b8 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 8).testBit t = true ↔ S (dig n t 1) = false) := by
    intro t ht
    rw [(tb_not n 2 m P23 prv 8 7 (by decide) (by decide) rfl rfl t ht), bnot_iff, b7 t ht, Bool.not_eq_true]
  have b9 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 9).testBit t = true ↔ ∃ u, u < n ∧ S u = false) := by
    intro t ht
    rw [(tb_ex n 2 m P23 prv 9 1 8 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [b8 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv] at h
      exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [b8 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv]; exact h⟩
  have b10 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 10).testBit t = true ↔ ∀ u, u < n → S u = true) := by
    intro t ht
    rw [(tb_not n 2 m P23 prv 10 9 (by decide) (by decide) rfl rfl t ht), bnot_iff, b9 t ht]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, hu, by simpa using hc⟩
    · rintro h ⟨u, hu, hf⟩
      rw [h u hu] at hf
      exact absurd hf (by decide)
  have b11 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 11).testBit t = true ↔ dig n t 1 = dig n t 2 ∧ S (dig n t 1) = true) := by
    intro t ht
    rw [(tb_and n 2 m P23 prv 11 6 7 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, b6 t ht, b7 t ht]
  have b12 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 12).testBit t = true ↔ S (dig n t 2) = true) := by
    intro t ht
    rw [(tb_ex n 2 m P23 prv 12 1 11 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [b11 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv, d12 n t v hn hv] at h
      rw [← h.1]
      exact h.2
    · intro h
      have hd := dig_lt n t 2 hn
      refine ⟨dig n t 2, hd, ?_⟩
      rw [b11 _ (setDig_lt n t 1 _ 2 hn le_rfl (by norm_num) hd ht), d11 n t _ hn hd, d12 n t _ hn hd]
      exact ⟨rfl, h⟩
  have b13 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 13).testBit t = true ↔ S (dig n t 2) = false) := by
    intro t ht
    rw [(tb_not n 2 m P23 prv 13 12 (by decide) (by decide) rfl rfl t ht), bnot_iff, b12 t ht, Bool.not_eq_true]
  have b14 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 14).testBit t = true ↔ dig n t 2 < dig n t 1 ∧ S (dig n t 2) = false) := by
    intro t ht
    rw [(tb_and n 2 m P23 prv 14 2 13 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, b2 t ht, b13 t ht]
  have b15 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 15).testBit t = true ↔ ∃ u, u < dig n t 1 ∧ S u = false) := by
    intro t ht
    rw [(tb_ex n 2 m P23 prv 15 2 14 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [b14 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d22 n t v hn hv, d21 n t v hn hv] at h
      exact ⟨v, h.1, h.2⟩
    · rintro ⟨u, hu, hf⟩
      have hun : u < n := lt_trans hu (dig_lt n t 1 hn)
      refine ⟨u, hun, ?_⟩
      rw [b14 _ (setDig_lt n t 2 u 2 hn (by norm_num) le_rfl hun ht), d22 n t u hn hun, d21 n t u hn hun]
      exact ⟨hu, hf⟩
  have b16 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 16).testBit t = true ↔ ∀ u, u < dig n t 1 → S u = true) := by
    intro t ht
    rw [(tb_not n 2 m P23 prv 16 15 (by decide) (by decide) rfl rfl t ht), bnot_iff, b15 t ht]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, hu, by simpa using hc⟩
    · rintro h ⟨u, hu, hf⟩
      rw [h u hu] at hf
      exact absurd hf (by decide)
  have b17 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 17).testBit t = true ↔
      S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) := by
    intro t ht
    rw [(tb_or n 2 m P23 prv 17 7 16 (by decide) (by decide) rfl rfl t), Bool.or_eq_true, b7 t ht, b16 t ht]
  have b18 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 18).testBit t = true ↔
      (S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false) := by
    intro t ht
    rw [(tb_and n 2 m P23 prv 18 17 9 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, b17 t ht, b9 t ht]
  have b19 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 19).testBit t = true ↔ False) := by
    intro t ht
    rw [tb_not n 2 m P23 prv 19 1 (by decide) (by decide) rfl rfl t ht, b1 t ht]
    simp
  have b20 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 20).testBit t = true ↔ False) := by
    intro t ht
    rw [tb_and n 2 m P23 prv 20 7 19 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, b19 t ht, and_false]
  have b21 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 21).testBit t = true ↔
      (S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false) := by
    intro t ht
    rw [tb_and n 2 m P23 prv 21 18 1 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, b1 t ht, b18 t ht]
    exact and_iff_left rfl
  have b22 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 22).testBit t = true ↔
      (S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false) := by
    intro t ht
    rw [tb_or n 2 m P23 prv 22 20 21 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, b20 t ht, b21 t ht, false_or]
  have b23 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m P23 prv) 23).testBit t = true ↔
      dig n t 1 = 0 ∨ ((S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false)) := by
    intro t ht
    rw [tb_or n 2 m P23 prv 23 4 22 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, b4 t ht, b22 t ht]
  exact ⟨b1, b2, b4, b6, b10, b23⟩

theorem fc (n m : ℕ) (hn : 1 ≤ n) (C : List Rule) (prv : List ℕ) (S : ℕ → Bool)
    (hS : ∀ t, t < n ^ 2 → ((getRel prv 23).testBit t = true ↔ S (dig n t 1) = true)) :
    (∀ t, t < n ^ 2 → (getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 1).testBit t = true) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 2).testBit t = true ↔ dig n t 2 < dig n t 1)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 4).testBit t = true ↔ dig n t 1 = 0)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 6).testBit t = true ↔ dig n t 1 = dig n t 2)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 10).testBit t = true ↔ ∀ u, u < n → S u = true)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ C) prv) 23).testBit t = true ↔
      dig n t 1 = 0 ∨ ((S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false))) := by
  obtain ⟨h1, h2, h4, h6, h10, h23⟩ := fc0 n m hn prv S hS
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [getRel_round_prefix n 2 m P23 C prv 1 (by decide) (by decide)]; exact h1 t ht
  · rw [getRel_round_prefix n 2 m P23 C prv 2 (by decide) (by decide)]; exact h2 t ht
  · rw [getRel_round_prefix n 2 m P23 C prv 4 (by decide) (by decide)]; exact h4 t ht
  · rw [getRel_round_prefix n 2 m P23 C prv 6 (by decide) (by decide)]; exact h6 t ht
  · rw [getRel_round_prefix n 2 m P23 C prv 10 (by decide) (by decide)]; exact h10 t ht
  · rw [getRel_round_prefix n 2 m P23 C prv 23 (by decide) (by decide)]; exact h23 t ht

theorem sc0a (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (S : ℕ → Bool)
    (hS : ∀ t, t < n ^ 2 → ((getRel prv 23).testBit t = true ↔ S (dig n t 1) = true)) :
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 36).testBit t = true ↔ ∀ u, u < n → S u = true)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 41).testBit t = true ↔ dig n t 1 = 0 ∨
      (((getRel prv 41).testBit t = true ∧ ¬ ∀ u, u < n → S u = true) ∨
        ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ∧ ∀ u, u < n → S u = true)))) := by
  obtain ⟨f1, -, f4, -, f10, -⟩ := fc n m hn Q18 prv S hS
  have b36 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 36).testBit t = true ↔ ∀ u, u < n → S u = true) := by
    intro t ht
    rw [tb_and n 2 m (P23 ++ Q18) prv 36 1 10 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, f1 t ht, f10 t ht]
    exact and_iff_right rfl
  have b37 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 37).testBit t = true ↔ ¬ ∀ u, u < n → S u = true) := by
    intro t ht
    rw [tb_not n 2 m (P23 ++ Q18) prv 37 36 (by decide) (by decide) rfl rfl t ht, bnot_iff, b36 t ht]
  have b38 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 38).testBit t = true ↔
      (getRel prv 41).testBit t = true ∧ ¬ ∀ u, u < n → S u = true) := by
    intro t ht
    rw [tb_and n 2 m (P23 ++ Q18) prv 38 24 37 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, b37 t ht,
      tb_prev n 2 m (P23 ++ Q18) prv 24 41 (by decide) (by decide) rfl t]
  have b39 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 39).testBit t = true ↔ (getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ∧ ∀ u, u < n → S u = true) := by
    intro t ht
    rw [tb_and n 2 m (P23 ++ Q18) prv 39 35 36 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, b36 t ht]
  have b41 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 41).testBit t = true ↔ dig n t 1 = 0 ∨
      (((getRel prv 41).testBit t = true ∧ ¬ ∀ u, u < n → S u = true) ∨
        ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ∧ ∀ u, u < n → S u = true))) := by
    intro t ht
    rw [tb_or n 2 m (P23 ++ Q18) prv 41 4 40 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, f4 t ht,
      tb_or n 2 m (P23 ++ Q18) prv 40 38 39 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, b38 t ht, b39 t ht]
  exact ⟨b36, b41⟩

theorem sc0b (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (S S2 : ℕ → Bool)
    (hS : ∀ t, t < n ^ 2 → ((getRel prv 23).testBit t = true ↔ S (dig n t 1) = true))
    (hS2 : ∀ t, t < n ^ 2 → ((getRel prv 41).testBit t = true ↔ S2 (dig n t 1) = true)) :
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 27).testBit t = true ↔ ∀ u, u < n → S2 u = true)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ↔
      (S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) ∧ ∃ u, u < n ∧ S2 u = false)) := by
  obtain ⟨-, f2, -, f6, -, -⟩ := fc n m hn Q18 prv S hS

  have c24 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 24).testBit t = true ↔ S2 (dig n t 1) = true) := by
    intro t ht
    rw [tb_prev n 2 m (P23 ++ Q18) prv 24 41 (by decide) (by decide) rfl t]
    exact hS2 t ht
  have c25 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 25).testBit t = true ↔ S2 (dig n t 1) = false) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 25 24 (by decide) (by decide) rfl rfl t ht), bnot_iff, c24 t ht, Bool.not_eq_true]
  have c26 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 26).testBit t = true ↔ ∃ u, u < n ∧ S2 u = false) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 26 1 25 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c25 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv] at h
      exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [c25 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv]; exact h⟩
  have c27 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 27).testBit t = true ↔ ∀ u, u < n → S2 u = true) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 27 26 (by decide) (by decide) rfl rfl t ht), bnot_iff, c26 t ht]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, hu, by simpa using hc⟩
    · rintro h ⟨u, hu, hf⟩
      rw [h u hu] at hf
      exact absurd hf (by decide)
  have c28 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 28).testBit t = true ↔ dig n t 1 = dig n t 2 ∧ S2 (dig n t 1) = true) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 28 6 24 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, f6 t ht, c24 t ht]
  have c29 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 29).testBit t = true ↔ S2 (dig n t 2) = true) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 29 1 28 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c28 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv, d12 n t v hn hv] at h
      rw [← h.1]
      exact h.2
    · intro h
      have hd := dig_lt n t 2 hn
      refine ⟨dig n t 2, hd, ?_⟩
      rw [c28 _ (setDig_lt n t 1 _ 2 hn le_rfl (by norm_num) hd ht), d11 n t _ hn hd, d12 n t _ hn hd]
      exact ⟨rfl, h⟩
  have c30 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 30).testBit t = true ↔ S2 (dig n t 2) = false) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 30 29 (by decide) (by decide) rfl rfl t ht), bnot_iff, c29 t ht, Bool.not_eq_true]
  have c31 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 31).testBit t = true ↔ dig n t 2 < dig n t 1 ∧ S2 (dig n t 2) = false) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 31 2 30 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, f2 t ht, c30 t ht]
  have c32 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 32).testBit t = true ↔ ∃ u, u < dig n t 1 ∧ S2 u = false) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 32 2 31 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c31 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d22 n t v hn hv, d21 n t v hn hv] at h
      exact ⟨v, h.1, h.2⟩
    · rintro ⟨u, hu, hf⟩
      have hun : u < n := lt_trans hu (dig_lt n t 1 hn)
      refine ⟨u, hun, ?_⟩
      rw [c31 _ (setDig_lt n t 2 u 2 hn (by norm_num) le_rfl hun ht), d22 n t u hn hun, d21 n t u hn hun]
      exact ⟨hu, hf⟩
  have c33 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 33).testBit t = true ↔ ∀ u, u < dig n t 1 → S2 u = true) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 33 32 (by decide) (by decide) rfl rfl t ht), bnot_iff, c32 t ht]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, hu, by simpa using hc⟩
    · rintro h ⟨u, hu, hf⟩
      rw [h u hu] at hf
      exact absurd hf (by decide)
  have c34 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 34).testBit t = true ↔
      S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) := by
    intro t ht
    rw [(tb_or n 2 m (P23 ++ Q18) prv 34 24 33 (by decide) (by decide) rfl rfl t), Bool.or_eq_true, c24 t ht, c33 t ht]
  have c35 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ↔
      (S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) ∧ ∃ u, u < n ∧ S2 u = false) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 35 34 26 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, c34 t ht, c26 t ht]
  exact ⟨c27, c35⟩


theorem lastdig (n K : ℕ) (hn : 1 ≤ n) : K % n = n - 1 ↔ n ∣ K + 1 := by
  have h := digs_iff n hn 1 K
  rw [pow_one] at h
  rw [← h]
  constructor
  · intro hk a ha
    rw [show a = 0 by omega, pow_zero, Nat.div_one]
    exact hk
  · intro hk
    simpa using hk 0 (by omega)

theorem wrap_iff (n K : ℕ) (hn : 1 ≤ n) : (∀ u, u < n → u ≤ K % n) ↔ n ∣ K + 1 := by
  rw [← lastdig n K hn]
  have hc := Nat.mod_lt K (by omega : n > 0)
  constructor
  · intro h
    have := h (n - 1) (by omega)
    omega
  · intro h u hu
    omega

theorem succ_mod_ite (n K : ℕ) (hn : 1 ≤ n) :
    (K + 1) % n = if K % n + 1 < n then K % n + 1 else 0 := by
  have := Nat.div_add_mod K n
  rw [show K + 1 = (K % n + 1) + n * (K / n) by omega, Nat.add_mul_mod_self_left]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hc := Nat.mod_lt K (by omega : n > 0)
    have h2 : K % n + 1 = n := by omega
    rw [h2, Nat.mod_self]

/-- one counter step: a set that is the initial segment {x ≤ c} (or empty before round one) -/
theorem cstep (n k x : ℕ) (S : ℕ → Bool) (hn : 1 ≤ n) (hx : x < n)
    (hS : ∀ y, S y = true ↔ (1 ≤ k ∧ y ≤ (k - 1) % n)) :
    (x = 0 ∨ ((S x = true ∨ ∀ u, u < x → S u = true) ∧ ∃ u, u < n ∧ S u = false)) ↔
      (1 ≤ k + 1 ∧ x ≤ (k + 1 - 1) % n) := by
  have hSf : ∀ y, S y = false ↔ ¬ (1 ≤ k ∧ y ≤ (k - 1) % n) := fun y => by rw [← hS y]; simp
  simp only [hS, hSf, Nat.add_sub_cancel]
  rcases k with _ | K
  · constructor
    · rintro (h | ⟨h1 | h2, _⟩)
      · subst h; simp
      · exact absurd h1.1 (by omega)
      · rcases Nat.eq_zero_or_pos x with h0 | hx0
        · subst h0; simp
        · exact absurd (h2 0 hx0).1 (by omega)
    · rintro ⟨-, h⟩
      left
      simpa using h
  · simp only [Nat.add_sub_cancel]
    have hc : K % n < n := Nat.mod_lt _ (by omega)
    rw [succ_mod_ite n K hn]
    split_ifs with h
    · constructor
      · rintro (h0 | ⟨h1 | h2, _⟩)
        · omega
        · omega
        · refine ⟨by omega, ?_⟩
          rcases Nat.eq_zero_or_pos x with h0 | hx0
          · omega
          · have := (h2 (x - 1) (by omega)).2
            omega
      · rintro ⟨-, hx'⟩
        by_cases hx0 : x = 0
        · left; exact hx0
        · right
          exact ⟨Or.inr (fun u hu => ⟨by omega, by omega⟩), K % n + 1, h, fun hc' => by omega⟩
    · constructor
      · rintro (h0 | ⟨_, u, hu, hnot⟩)
        · omega
        · exact absurd ⟨by omega, by omega⟩ hnot
      · rintro ⟨-, hx'⟩
        left
        omega

/-- the first digit counter over the rounds, for any list that starts with the 23 rules -/
theorem inv1 (n m : ℕ) (hn : 1 ≤ n) (C : List Rule) : ∀ k,
    (∀ t, t < n ^ 2 → ((getRel (iter n 2 m (P23 ++ C) k ((P23 ++ C).map fun _ => 0)) 23).testBit t = true ↔
      (1 ≤ k ∧ dig n t 1 ≤ (k - 1) % n))) ∧
    (∀ t, t < n ^ 2 → ((getRel (iter n 2 m (P23 ++ C) k ((P23 ++ C).map fun _ => 0)) 1).testBit t = true ↔
      1 ≤ k)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun t _ => ?_, fun t _ => ?_⟩ <;> simp only [iter] <;> rw [getRel_zeros] <;> simp
  | succ k ih =>
    rw [iter_succ']
    have hSx : ∀ y, (fun x => decide (1 ≤ k ∧ x ≤ (k - 1) % n)) y = true ↔ (1 ≤ k ∧ y ≤ (k - 1) % n) :=
      fun y => by simp
    obtain ⟨f1, -, -, -, -, f23⟩ := fc n m hn C (iter n 2 m (P23 ++ C) k ((P23 ++ C).map fun _ => 0))
      (fun x => decide (1 ≤ k ∧ x ≤ (k - 1) % n))
      (fun t ht => by rw [ih.1 t ht]; simp)
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [f23 t ht]
      exact cstep n k (dig n t 1) _ hn (dig_lt n t 1 hn) hSx
    · exact ⟨fun _ => by omega, fun _ => f1 t ht⟩


theorem pref41 (n m : ℕ) (C : List Rule) (prv : List ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ 41) :
    getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ (Q18 ++ C)) prv) i =
      getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) i := by
  rw [← List.append_assoc]
  exact getRel_round_prefix n 2 m (P23 ++ Q18) C prv i hi1 (by simpa using hi)

theorem seg_full (n X : ℕ) (hn : 1 ≤ n) : (∀ u, u < n → u ≤ X % n) ↔ X % n = n - 1 := by
  have hc := Nat.mod_lt X (by omega : n > 0)
  constructor
  · intro h
    have := h (n - 1) (by omega)
    omega
  · intro h u hu
    omega

theorem cstepP (n x c : ℕ) (b : Prop) [Decidable b] (hn : 1 ≤ n) (hx : x < n) (hc : c < n) :
    (x = 0 ∨ (((b ∧ x ≤ c) ∨ ∀ u, u < x → b ∧ u ≤ c) ∧ ∃ u, u < n ∧ ¬ (b ∧ u ≤ c))) ↔
      x ≤ (if b then (c + 1) % n else 0) := by
  by_cases hb : b
  · rw [if_pos hb]
    have hm : (c + 1) % n = if c + 1 < n then c + 1 else 0 := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show c + 1 = n by omega, Nat.mod_self]
    rw [hm]
    split_ifs with h
    · constructor
      · rintro (h0 | ⟨h1 | h2, _⟩)
        · omega
        · omega
        · rcases Nat.eq_zero_or_pos x with h0 | hx0
          · omega
          · have := (h2 (x - 1) (by omega)).2
            omega
      · intro hx'
        by_cases hx0 : x = 0
        · left; exact hx0
        · right
          exact ⟨Or.inr (fun u hu => ⟨hb, by omega⟩), c + 1, h, fun hc' => by omega⟩
    · constructor
      · rintro (h0 | ⟨_, u, hu, hnot⟩)
        · omega
        · exact absurd ⟨hb, by omega⟩ hnot
      · intro hx'
        left
        omega
  · rw [if_neg hb]
    constructor
    · rintro (h0 | ⟨h1 | h2, _⟩)
      · omega
      · exact absurd h1.1 hb
      · rcases Nat.eq_zero_or_pos x with h0 | hx0
        · omega
        · exact absurd (h2 0 hx0).1 hb
    · intro hx'
      left
      omega

/-- the second digit counter over the rounds -/
theorem inv2 (n m : ℕ) (hn : 1 ≤ n) (C : List Rule) : ∀ k, ∀ t, t < n ^ 2 →
    ((getRel (iter n 2 m (P23 ++ (Q18 ++ C)) k ((P23 ++ (Q18 ++ C)).map fun _ => 0)) 41).testBit t = true ↔
      (1 ≤ k ∧ dig n t 1 ≤ ((k - 1) / n) % n)) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp only [iter]
    rw [getRel_zeros]
    simp
  | succ k ih =>
    intro t ht
    rw [iter_succ', pref41 n m C _ 41 (by decide) (by decide)]
    have i1 := inv1 n m hn (Q18 ++ C) k
    have hS1 : ∀ t, t < n ^ 2 →
        ((getRel (iter n 2 m (P23 ++ (Q18 ++ C)) k ((P23 ++ (Q18 ++ C)).map fun _ => 0)) 23).testBit t = true ↔
          (fun x => decide (1 ≤ k ∧ x ≤ (k - 1) % n)) (dig n t 1) = true) := fun t ht => by
      rw [i1.1 t ht]; simp
    have hS2 : ∀ t, t < n ^ 2 →
        ((getRel (iter n 2 m (P23 ++ (Q18 ++ C)) k ((P23 ++ (Q18 ++ C)).map fun _ => 0)) 41).testBit t = true ↔
          (fun x => decide (1 ≤ k ∧ x ≤ ((k - 1) / n) % n)) (dig n t 1) = true) := fun t ht => by
      rw [ih t ht]; simp
    obtain ⟨-, a41⟩ := sc0a n m hn _ (fun x => decide (1 ≤ k ∧ x ≤ (k - 1) % n)) hS1
    obtain ⟨-, b35⟩ := sc0b n m hn _ (fun x => decide (1 ≤ k ∧ x ≤ (k - 1) % n)) (fun x => decide (1 ≤ k ∧ x ≤ ((k - 1) / n) % n)) hS1 hS2
    rw [a41 t ht, b35 t ht, ih t ht]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.add_sub_cancel]
    have hx := dig_lt n t 1 hn
    have hc2 : ((k - 1) / n) % n < n := Nat.mod_lt _ (by omega)
    by_cases hW : ∀ u, u < n → 1 ≤ k ∧ u ≤ (k - 1) % n
    · rw [eq_true hW]
      simp only [not_true_eq_false, and_false, false_or, and_true]
      rw [cstepP n (dig n t 1) (((k - 1) / n) % n) (1 ≤ k) hn hx hc2]
      have hk : 1 ≤ k := (hW 0 (by omega)).1
      obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
      have hd : n ∣ K + 1 := (wrap_iff n K hn).1 (fun u hu => by simpa using (hW u hu).2)
      rw [if_pos hk]
      simp only [Nat.add_sub_cancel]
      rw [Nat.succ_div_of_dvd hd, Nat.mod_add_mod]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
    · rw [eq_false hW]
      simp only [not_false_eq_true, and_true, and_false, or_false]
      rcases k with _ | K
      · simp
      · have hnd : ¬ n ∣ K + 1 := fun hd =>
          hW (fun u hu => ⟨by omega, by simpa using (wrap_iff n K hn).2 hd u hu⟩)
        simp only [Nat.add_sub_cancel]
        rw [Nat.succ_div_of_not_dvd hnd]
        constructor
        · rintro (h0 | ⟨_, h⟩)
          · exact ⟨by omega, by omega⟩
          · exact ⟨by omega, h⟩
        · rintro ⟨_, h⟩
          right
          exact ⟨by omega, h⟩


theorem sc0c (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (S2 : ℕ → Bool)
    (hS2 : ∀ t, t < n ^ 2 → ((getRel prv 41).testBit t = true ↔ S2 (dig n t 1) = true)) :
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 33).testBit t = true ↔
      ∀ u, u < dig n t 1 → S2 u = true)) ∧
    (∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ↔
      (S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) ∧ ∃ u, u < n ∧ S2 u = false)) := by
  have f2 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 2).testBit t = true ↔ dig n t 2 < dig n t 1) := by
    intro t ht
    rw [tb_lt n 2 m (P23 ++ Q18) prv 2 2 1 (by decide) (by decide) rfl t ht, decide_eq_true_eq]
  have f6 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 6).testBit t = true ↔ dig n t 1 = dig n t 2) := by
    intro t ht
    rw [tb_eq n 2 m (P23 ++ Q18) prv 6 1 2 (by decide) (by decide) rfl t ht, beq_iff_eq]
  have c24 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 24).testBit t = true ↔ S2 (dig n t 1) = true) := by
    intro t ht
    rw [tb_prev n 2 m (P23 ++ Q18) prv 24 41 (by decide) (by decide) rfl t]
    exact hS2 t ht
  have c25 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 25).testBit t = true ↔ S2 (dig n t 1) = false) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 25 24 (by decide) (by decide) rfl rfl t ht), bnot_iff, c24 t ht, Bool.not_eq_true]
  have c26 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 26).testBit t = true ↔ ∃ u, u < n ∧ S2 u = false) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 26 1 25 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c25 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv] at h
      exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [c25 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv]; exact h⟩
  have c28 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 28).testBit t = true ↔ dig n t 1 = dig n t 2 ∧ S2 (dig n t 1) = true) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 28 6 24 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, f6 t ht, c24 t ht]
  have c29 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 29).testBit t = true ↔ S2 (dig n t 2) = true) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 29 1 28 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c28 _ (setDig_lt n t 1 v 2 hn le_rfl (by norm_num) hv ht), d11 n t v hn hv, d12 n t v hn hv] at h
      rw [← h.1]
      exact h.2
    · intro h
      have hd := dig_lt n t 2 hn
      refine ⟨dig n t 2, hd, ?_⟩
      rw [c28 _ (setDig_lt n t 1 _ 2 hn le_rfl (by norm_num) hd ht), d11 n t _ hn hd, d12 n t _ hn hd]
      exact ⟨rfl, h⟩
  have c30 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 30).testBit t = true ↔ S2 (dig n t 2) = false) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 30 29 (by decide) (by decide) rfl rfl t ht), bnot_iff, c29 t ht, Bool.not_eq_true]
  have c31 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 31).testBit t = true ↔ dig n t 2 < dig n t 1 ∧ S2 (dig n t 2) = false) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 31 2 30 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, f2 t ht, c30 t ht]
  have c32 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 32).testBit t = true ↔ ∃ u, u < dig n t 1 ∧ S2 u = false) := by
    intro t ht
    rw [(tb_ex n 2 m (P23 ++ Q18) prv 32 2 31 (by decide) (by decide) rfl rfl t ht)]
    constructor
    · rintro ⟨v, hv, h⟩
      rw [c31 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d22 n t v hn hv, d21 n t v hn hv] at h
      exact ⟨v, h.1, h.2⟩
    · rintro ⟨u, hu, hf⟩
      have hun : u < n := lt_trans hu (dig_lt n t 1 hn)
      refine ⟨u, hun, ?_⟩
      rw [c31 _ (setDig_lt n t 2 u 2 hn (by norm_num) le_rfl hun ht), d22 n t u hn hun, d21 n t u hn hun]
      exact ⟨hu, hf⟩
  have c33 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 33).testBit t = true ↔ ∀ u, u < dig n t 1 → S2 u = true) := by
    intro t ht
    rw [(tb_not n 2 m (P23 ++ Q18) prv 33 32 (by decide) (by decide) rfl rfl t ht), bnot_iff, c32 t ht]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, hu, by simpa using hc⟩
    · rintro h ⟨u, hu, hf⟩
      rw [h u hu] at hf
      exact absurd hf (by decide)
  have c34 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 34).testBit t = true ↔
      S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) := by
    intro t ht
    rw [(tb_or n 2 m (P23 ++ Q18) prv 34 24 33 (by decide) (by decide) rfl rfl t), Bool.or_eq_true, c24 t ht, c33 t ht]
  have c35 : ∀ t, t < n ^ 2 → ((getRel (PEqualNP.UniformTemplate.round n 2 m (P23 ++ Q18) prv) 35).testBit t = true ↔
      (S2 (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S2 u = true) ∧ ∃ u, u < n ∧ S2 u = false) := by
    intro t ht
    rw [(tb_and n 2 m (P23 ++ Q18) prv 35 34 26 (by decide) (by decide) rfl rfl t), Bool.and_eq_true, c34 t ht, c26 t ht]
  exact ⟨c33, c35⟩

theorem main :
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
    let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
    ∀ S : ℕ → Bool,
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 41) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 33) t = true ↔ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → S u = true) ∧
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 35) t = true ↔
          ((S (PEqualNP.UniformTemplate.dig n t 1) = true ∨ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → S u = true) ∧ ∃ u : ℕ, u < n ∧ S u = false)) := by
  intro n m k hn
  show ∀ S : ℕ → Bool,
    (∀ t, t < n ^ 2 → ((getRel (iter n 2 m (P23 ++ Q18) k ((P23 ++ Q18).map fun _ => 0)) 41).testBit t = true ↔
      S (dig n t 1) = true)) →
    ∀ t, t < n ^ 2 →
      (((getRel (iter n 2 m (P23 ++ Q18) (k + 1) ((P23 ++ Q18).map fun _ => 0)) 33).testBit t = true ↔
        ∀ u, u < dig n t 1 → S u = true) ∧
      ((getRel (iter n 2 m (P23 ++ Q18) (k + 1) ((P23 ++ Q18).map fun _ => 0)) 35).testBit t = true ↔
        ((S (dig n t 1) = true ∨ ∀ u, u < dig n t 1 → S u = true) ∧ ∃ u, u < n ∧ S u = false)))
  intro S hS t ht
  rw [iter_succ']
  obtain ⟨c33, c35⟩ := sc0c n m hn _ S hS
  exact ⟨c33 t ht, c35 t ht⟩

end PEqualNP.Outside.L_lib_25304_aux

theorem PEqualNP.Outside.L_lib_25304 :
  ∀ n m k : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
    let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
    ∀ S : ℕ → Bool,
      (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 41) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
      ∀ t : ℕ, t < n ^ 2 →
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 33) t = true ↔ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → S u = true) ∧
        (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 35) t = true ↔
          ((S (PEqualNP.UniformTemplate.dig n t 1) = true ∨ ∀ u : ℕ, u < (PEqualNP.UniformTemplate.dig n t 1) → S u = true) ∧ ∃ u : ℕ, u < n ∧ S u = false)) := by
  exact PEqualNP.Outside.L_lib_25304_aux.main
