import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25336_aux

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

def enc (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => enc col k + col k * 3 ^ k

theorem enc_succ (col : ℕ → ℕ) (k : ℕ) : enc col (k + 1) = enc col k + col k * 3 ^ k := rfl

theorem enc_spec (col : ℕ → ℕ) (hc : ∀ u, col u < 3) :
    ∀ k, enc col k < 3 ^ k ∧ ∀ u, u < k → (enc col k / 3 ^ u) % 3 = col u := by
  intro k
  induction k with
  | zero => exact ⟨by simp [enc], fun u hu => absurd hu (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hk : 0 < 3 ^ k := pow_pos (by norm_num) k
    rw [enc_succ]
    refine ⟨?_, ?_⟩
    · have h2 : col k * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by have := hc k; omega)
      rw [pow_succ]; omega
    · intro u hu
      rcases Nat.lt_or_ge u k with hlt | hge
      · have e : col k * 3 ^ k = 3 ^ u * (3 * (col k * 3 ^ (k - u - 1))) := by
          have h3 : 3 ^ k = 3 ^ u * (3 * 3 ^ (k - u - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [h3]; ring
        rw [e, Nat.add_mul_div_left _ _ (pow_pos (by norm_num : (0:ℕ) < 3) u), Nat.add_mul_mod_self_left]
        exact ih2 u hlt
      · have heq : u = k := by omega
        subst heq
        rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt ih1, zero_add, Nat.mod_eq_of_lt (hc _)]

theorem threeCol_iff (n m : ℕ) : threeCol n m = true ↔
    ∃ col : ℕ → ℕ, (∀ u, u < n → col u < 3) ∧
      ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, -, hc⟩
    refine ⟨fun u => dig 3 c (u + 1), fun u _ => dig_lt 3 c (u + 1) (by norm_num),
      fun u v hu hv huv heq => ?_⟩
    have heq' : dig 3 c (u + 1) = dig 3 c (v + 1) := heq
    have h2 := hc u hu v hv
    simp [huv, heq'] at h2
  · rintro ⟨col, hcol, hadj⟩
    obtain ⟨h1, h2⟩ := enc_spec (fun u => col u % 3) (fun u => Nat.mod_lt _ (by norm_num)) n
    refine ⟨enc (fun u => col u % 3) n, h1, ?_⟩
    have dg : ∀ u, u < n → dig 3 (enc (fun u => col u % 3) n) (u + 1) = col u := by
      intro u hu
      unfold dig
      rw [Nat.add_sub_cancel, h2 u hu]
      exact Nat.mod_eq_of_lt (hcol u hu)
    intro u hu v hv
    rw [dg u hu, dg v hv]
    cases h : adj m u v
    · simp
    · have := hadj u v hu hv h
      simp [this]

theorem adj_symm (m u v : ℕ) : adj m u v = adj m v u := by
  have h1 : pairIdx u v = pairIdx v u := by simp only [pairIdx, min_comm u v, max_comm u v]
  unfold adj
  rw [h1, bne_comm]

theorem adj_ne {m u v : ℕ} (h : adj m u v = true) : u ≠ v := by
  intro he; subst he; simp [adj] at h

theorem g11 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 1 = v :=
  dig_setDig_self n t 1 v hn hv
theorem g12 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 2 = dig n t 2 :=
  dig_setDig_ne n t 1 2 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g13 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 1 v) 3 = dig n t 3 :=
  dig_setDig_ne n t 1 3 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g21 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 1 = dig n t 1 :=
  dig_setDig_ne n t 2 1 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g22 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 2 = v :=
  dig_setDig_self n t 2 v hn hv
theorem g23 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 2 v) 3 = dig n t 3 :=
  dig_setDig_ne n t 2 3 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g31 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 1 = dig n t 1 :=
  dig_setDig_ne n t 3 1 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g32 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 2 = dig n t 2 :=
  dig_setDig_ne n t 3 2 v hn (by norm_num) (by norm_num) (by norm_num) hv
theorem g33 (n t v : ℕ) (hn : 1 ≤ n) (hv : v < n) : dig n (setDig n t 3 v) 3 = v :=
  dig_setDig_self n t 3 v hn hv

theorem any_ex3 (n t a : ℕ) (f : ℕ → Bool) (hn : 1 ≤ n) (ha : 1 ≤ a) (ha3 : a ≤ 3) (ht : t < n ^ 3) :
    ((List.range n).any fun v => decide (setDig n t a v < n ^ 3) && f (setDig n t a v)) = true ↔
      ∃ v, v < n ∧ f (setDig n t a v) = true := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, -, h⟩; exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩; exact ⟨v, hv, setDig_lt n t a v 3 hn ha ha3 hv ht, h⟩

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
theorem exr1 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    (∃ v, v < n ∧ f (setDig n t 1 v) = true) ↔ ∃ v, v < n ∧ P v (dig n t 2) (dig n t 3) := by
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 1 v 3 hn le_rfl (by norm_num) hv ht), g11 n t v hn hv, g12 n t v hn hv, g13 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 1 v 3 hn le_rfl (by norm_num) hv ht), g11 n t v hn hv, g12 n t v hn hv, g13 n t v hn hv]
    exact h

theorem exr2 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    (∃ v, v < n ∧ f (setDig n t 2 v) = true) ↔ ∃ v, v < n ∧ P (dig n t 1) v (dig n t 3) := by
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 2 v 3 hn (by norm_num) (by norm_num) hv ht), g21 n t v hn hv, g22 n t v hn hv, g23 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 2 v 3 hn (by norm_num) (by norm_num) hv ht), g21 n t v hn hv, g22 n t v hn hv, g23 n t v hn hv]
    exact h

theorem exr3 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    (∃ v, v < n ∧ f (setDig n t 3 v) = true) ↔ ∃ v, v < n ∧ P (dig n t 1) (dig n t 2) v := by
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 3 v 3 hn (by norm_num) le_rfl hv ht), g31 n t v hn hv, g32 n t v hn hv, g33 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 3 v 3 hn (by norm_num) le_rfl hv ht), g31 n t v hn hv, g32 n t v hn hv, g33 n t v hn hv]
    exact h

def F1 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x1 = x2
def F2 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F1 n m x1 x2 x3
def F3 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := adj m x1 x2 = true
def F4 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F3 n m x1 x2 x3
def F5 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F2 n m x1 x2 x3 ∧ F4 n m x1 x2 x3
def F6 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x1 = x3
def F7 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F6 n m x1 x2 x3
def F8 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := adj m x1 x3 = true
def F9 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F8 n m x1 x2 x3
def F10 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F7 n m x1 x2 x3 ∧ F9 n m x1 x2 x3
def F11 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := adj m x2 x3 = true
def F12 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F5 n m x1 x2 x3 ∧ F10 n m x1 x2 x3
def F13 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F12 n m x1 x2 x3
def F14 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F13 n m x1 x2 v
def F15 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F14 n m x1 v x3
def F16 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F15 n m x1 x2 x3
def F17 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x2 < x1
def F18 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x2 = x1
def F19 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F18 n m x1 x2 x3
def F20 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := adj m x2 x1 = true
def F21 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F20 n m x1 x2 x3
def F22 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F19 n m x1 x2 x3 ∧ F21 n m x1 x2 x3
def F23 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x2 = x3
def F24 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F23 n m x1 x2 x3
def F25 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F11 n m x1 x2 x3
def F26 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F24 n m x1 x2 x3 ∧ F25 n m x1 x2 x3
def F27 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F22 n m x1 x2 x3 ∧ F26 n m x1 x2 x3
def F28 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F8 n m x1 x2 x3 ∧ F27 n m x1 x2 x3
def F29 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F28 n m x1 x2 v
def F30 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F29 n m v x2 x3
def F31 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F30 n m x1 x2 x3
def F32 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F17 n m x1 x2 x3 ∧ F31 n m x1 x2 x3
def F33 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F32 n m x1 v x3
def F34 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F33 n m x1 x2 x3
def F35 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F16 n m x1 x2 x3 ∧ F34 n m x1 x2 x3
def F36 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F3 n m x1 x2 x3 ∧ F35 n m x1 x2 x3
def F37 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F36 n m v x2 x3
def F38 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := x1 < x2
def F39 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F16 n m x1 x2 x3 ∧ F38 n m x1 x2 x3
def F40 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F39 n m v x2 x3
def F41 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ¬ F40 n m x1 x2 x3
def F42 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F31 n m x1 x2 x3 ∧ F41 n m x1 x2 x3
def F43 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F20 n m x1 x2 x3 ∧ F42 n m x1 x2 x3
def F44 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F43 n m x1 v x3
def F45 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F8 n m x1 x2 x3 ∧ F35 n m x1 x2 x3
def F46 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F45 n m v x2 x3
def F47 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F3 n m x1 x2 x3 ∧ F44 n m x1 x2 x3
def F48 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F37 n m x1 x2 x3 ∧ F47 n m x1 x2 x3
def F49 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F46 n m x1 x2 x3
def F50 (n m : ℕ) (x1 x2 x3 : ℕ) : Prop := F37 n m x1 x2 x3 ∧ F49 n m x1 x2 x3
def F51 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := X62 x1 x2 x3
def F52 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := X59 x1 x2 x3
def F53 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F23 n m x1 x2 x3 ∧ F51 n m X59 X62 x1 x2 x3
def F54 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F53 n m X59 X62 x1 v x3
def F55 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F23 n m x1 x2 x3 ∧ F52 n m X59 X62 x1 x2 x3
def F56 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F55 n m X59 X62 x1 v x3
def F57 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F50 n m x1 x2 x3 ∧ F54 n m X59 X62 x1 x2 x3
def F58 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F57 n m X59 X62 x1 x2 v
def F59 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F48 n m x1 x2 x3 ∨ F58 n m X59 X62 x1 x2 x3
def F60 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F50 n m x1 x2 x3 ∧ F56 n m X59 X62 x1 x2 x3
def F61 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F60 n m X59 X62 x1 x2 v
def F62 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F1 n m x1 x2 x3 ∨ F61 n m X59 X62 x1 x2 x3
def F63 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F1 n m x1 x2 x3 ∧ F59 n m X59 X62 x1 x2 x3
def F64 (n m : ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F63 n m X59 X62 x1 x2 x3

abbrev TT : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1, Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25, Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31, Rule.ex 2 32, Rule.not 33, Rule.and 16 34, Rule.and 3 35, Rule.ex 1 36, Rule.lt 1 2, Rule.and 16 38, Rule.ex 1 39, Rule.not 40, Rule.and 31 41, Rule.and 20 42, Rule.ex 2 43, Rule.and 8 35, Rule.ex 1 45, Rule.and 3 44, Rule.and 37 47, Rule.and 11 46, Rule.and 37 49, Rule.prev 62, Rule.prev 59, Rule.and 23 51, Rule.ex 2 53, Rule.and 23 52, Rule.ex 2 55, Rule.and 50 54, Rule.ex 3 57, Rule.or 48 58, Rule.and 50 56, Rule.ex 3 60, Rule.or 1 61, Rule.and 1 59, Rule.not 63]

theorem e1 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 1) t = true ↔ F1 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F1
  rw [tb_eq n 3 m TT prv 1 1 2 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e2 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 2) t = true ↔ F2 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F2
  rw [tb_not n 3 m TT prv 2 1 (by decide) (by decide) rfl rfl t ht, bnot_iff, e1 n m hn prv t ht]

theorem e3 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 3) t = true ↔ F3 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F3
  rw [tb_E n 3 m TT prv 3 1 2 (by decide) (by decide) rfl t ht]

theorem e4 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 4) t = true ↔ F4 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F4
  rw [tb_not n 3 m TT prv 4 3 (by decide) (by decide) rfl rfl t ht, bnot_iff, e3 n m hn prv t ht]

theorem e5 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 5) t = true ↔ F5 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F5
  rw [tb_and n 3 m TT prv 5 2 4 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e2 n m hn prv t ht, e4 n m hn prv t ht]

theorem e6 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 6) t = true ↔ F6 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F6
  rw [tb_eq n 3 m TT prv 6 1 3 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e7 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 7) t = true ↔ F7 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F7
  rw [tb_not n 3 m TT prv 7 6 (by decide) (by decide) rfl rfl t ht, bnot_iff, e6 n m hn prv t ht]

theorem e8 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 8) t = true ↔ F8 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F8
  rw [tb_E n 3 m TT prv 8 1 3 (by decide) (by decide) rfl t ht]

theorem e9 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 9) t = true ↔ F9 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F9
  rw [tb_not n 3 m TT prv 9 8 (by decide) (by decide) rfl rfl t ht, bnot_iff, e8 n m hn prv t ht]

theorem e10 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 10) t = true ↔ F10 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F10
  rw [tb_and n 3 m TT prv 10 7 9 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e7 n m hn prv t ht, e9 n m hn prv t ht]

theorem e11 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 11) t = true ↔ F11 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F11
  rw [tb_E n 3 m TT prv 11 2 3 (by decide) (by decide) rfl t ht]

theorem e12 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 12) t = true ↔ F12 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F12
  rw [tb_and n 3 m TT prv 12 5 10 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e5 n m hn prv t ht, e10 n m hn prv t ht]

theorem e13 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 13) t = true ↔ F13 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F13
  rw [tb_and n 3 m TT prv 13 11 12 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e11 n m hn prv t ht, e12 n m hn prv t ht]

theorem e14 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 14) t = true ↔ F14 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F14
  rw [tb_ex n 3 m TT prv 14 3 13 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 13) s) (F13 n m) hn (e13 n m hn prv) t ht

theorem e15 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 15) t = true ↔ F15 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F15
  rw [tb_ex n 3 m TT prv 15 2 14 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 14) s) (F14 n m) hn (e14 n m hn prv) t ht

theorem e16 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 16) t = true ↔ F16 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F16
  rw [tb_not n 3 m TT prv 16 15 (by decide) (by decide) rfl rfl t ht, bnot_iff, e15 n m hn prv t ht]

theorem e17 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 17) t = true ↔ F17 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F17
  rw [tb_lt n 3 m TT prv 17 2 1 (by decide) (by decide) rfl t ht, decide_eq_true_eq]

theorem e18 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 18) t = true ↔ F18 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F18
  rw [tb_eq n 3 m TT prv 18 2 1 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e19 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 19) t = true ↔ F19 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F19
  rw [tb_not n 3 m TT prv 19 18 (by decide) (by decide) rfl rfl t ht, bnot_iff, e18 n m hn prv t ht]

theorem e20 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 20) t = true ↔ F20 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F20
  rw [tb_E n 3 m TT prv 20 2 1 (by decide) (by decide) rfl t ht]

theorem e21 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 21) t = true ↔ F21 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F21
  rw [tb_not n 3 m TT prv 21 20 (by decide) (by decide) rfl rfl t ht, bnot_iff, e20 n m hn prv t ht]

theorem e22 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 22) t = true ↔ F22 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F22
  rw [tb_and n 3 m TT prv 22 19 21 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e19 n m hn prv t ht, e21 n m hn prv t ht]

theorem e23 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 23) t = true ↔ F23 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F23
  rw [tb_eq n 3 m TT prv 23 2 3 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e24 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 24) t = true ↔ F24 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F24
  rw [tb_not n 3 m TT prv 24 23 (by decide) (by decide) rfl rfl t ht, bnot_iff, e23 n m hn prv t ht]

theorem e25 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 25) t = true ↔ F25 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F25
  rw [tb_not n 3 m TT prv 25 11 (by decide) (by decide) rfl rfl t ht, bnot_iff, e11 n m hn prv t ht]

theorem e26 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 26) t = true ↔ F26 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F26
  rw [tb_and n 3 m TT prv 26 24 25 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e24 n m hn prv t ht, e25 n m hn prv t ht]

theorem e27 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 27) t = true ↔ F27 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F27
  rw [tb_and n 3 m TT prv 27 22 26 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e22 n m hn prv t ht, e26 n m hn prv t ht]

theorem e28 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 28) t = true ↔ F28 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F28
  rw [tb_and n 3 m TT prv 28 8 27 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e8 n m hn prv t ht, e27 n m hn prv t ht]

theorem e29 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 29) t = true ↔ F29 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F29
  rw [tb_ex n 3 m TT prv 29 3 28 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 28) s) (F28 n m) hn (e28 n m hn prv) t ht

theorem e30 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 30) t = true ↔ F30 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F30
  rw [tb_ex n 3 m TT prv 30 1 29 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 29) s) (F29 n m) hn (e29 n m hn prv) t ht

theorem e31 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 31) t = true ↔ F31 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F31
  rw [tb_not n 3 m TT prv 31 30 (by decide) (by decide) rfl rfl t ht, bnot_iff, e30 n m hn prv t ht]

theorem e32 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 32) t = true ↔ F32 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F32
  rw [tb_and n 3 m TT prv 32 17 31 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e17 n m hn prv t ht, e31 n m hn prv t ht]

theorem e33 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 33) t = true ↔ F33 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F33
  rw [tb_ex n 3 m TT prv 33 2 32 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 32) s) (F32 n m) hn (e32 n m hn prv) t ht

theorem e34 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 34) t = true ↔ F34 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F34
  rw [tb_not n 3 m TT prv 34 33 (by decide) (by decide) rfl rfl t ht, bnot_iff, e33 n m hn prv t ht]

theorem e35 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 35) t = true ↔ F35 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F35
  rw [tb_and n 3 m TT prv 35 16 34 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e16 n m hn prv t ht, e34 n m hn prv t ht]

theorem e36 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 36) t = true ↔ F36 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F36
  rw [tb_and n 3 m TT prv 36 3 35 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e3 n m hn prv t ht, e35 n m hn prv t ht]

theorem e37 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 37) t = true ↔ F37 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F37
  rw [tb_ex n 3 m TT prv 37 1 36 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 36) s) (F36 n m) hn (e36 n m hn prv) t ht

theorem e38 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 38) t = true ↔ F38 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F38
  rw [tb_lt n 3 m TT prv 38 1 2 (by decide) (by decide) rfl t ht, decide_eq_true_eq]

theorem e39 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 39) t = true ↔ F39 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F39
  rw [tb_and n 3 m TT prv 39 16 38 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e16 n m hn prv t ht, e38 n m hn prv t ht]

theorem e40 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 40) t = true ↔ F40 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F40
  rw [tb_ex n 3 m TT prv 40 1 39 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 39) s) (F39 n m) hn (e39 n m hn prv) t ht

theorem e41 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 41) t = true ↔ F41 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F41
  rw [tb_not n 3 m TT prv 41 40 (by decide) (by decide) rfl rfl t ht, bnot_iff, e40 n m hn prv t ht]

theorem e42 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 42) t = true ↔ F42 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F42
  rw [tb_and n 3 m TT prv 42 31 41 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e31 n m hn prv t ht, e41 n m hn prv t ht]

theorem e43 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 43) t = true ↔ F43 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F43
  rw [tb_and n 3 m TT prv 43 20 42 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e20 n m hn prv t ht, e42 n m hn prv t ht]

theorem e44 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 44) t = true ↔ F44 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F44
  rw [tb_ex n 3 m TT prv 44 2 43 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 43) s) (F43 n m) hn (e43 n m hn prv) t ht

theorem e45 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 45) t = true ↔ F45 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F45
  rw [tb_and n 3 m TT prv 45 8 35 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e8 n m hn prv t ht, e35 n m hn prv t ht]

theorem e46 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 46) t = true ↔ F46 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F46
  rw [tb_ex n 3 m TT prv 46 1 45 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 45) s) (F45 n m) hn (e45 n m hn prv) t ht

theorem e47 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 47) t = true ↔ F47 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F47
  rw [tb_and n 3 m TT prv 47 3 44 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e3 n m hn prv t ht, e44 n m hn prv t ht]

theorem e48 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 48) t = true ↔ F48 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F48
  rw [tb_and n 3 m TT prv 48 37 47 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e37 n m hn prv t ht, e47 n m hn prv t ht]

theorem e49 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 49) t = true ↔ F49 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F49
  rw [tb_and n 3 m TT prv 49 11 46 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e11 n m hn prv t ht, e46 n m hn prv t ht]

theorem e50 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 50) t = true ↔ F50 n m (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F50
  rw [tb_and n 3 m TT prv 50 37 49 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e37 n m hn prv t ht, e49 n m hn prv t ht]

theorem e51 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 51) t = true ↔ F51 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F51
  rw [tb_prev n 3 m TT prv 51 62 (by decide) (by decide) rfl t]
  exact h62 t ht

theorem e52 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 52) t = true ↔ F52 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F52
  rw [tb_prev n 3 m TT prv 52 59 (by decide) (by decide) rfl t]
  exact h59 t ht

theorem e53 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 53) t = true ↔ F53 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F53
  rw [tb_and n 3 m TT prv 53 23 51 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e23 n m hn prv t ht, e51 n m hn prv X59 X62 h59 h62 t ht]

theorem e54 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 54) t = true ↔ F54 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F54
  rw [tb_ex n 3 m TT prv 54 2 53 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 53) s) (F53 n m X59 X62) hn (e53 n m hn prv X59 X62 h59 h62) t ht

theorem e55 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 55) t = true ↔ F55 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F55
  rw [tb_and n 3 m TT prv 55 23 52 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e23 n m hn prv t ht, e52 n m hn prv X59 X62 h59 h62 t ht]

theorem e56 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 56) t = true ↔ F56 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F56
  rw [tb_ex n 3 m TT prv 56 2 55 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 55) s) (F55 n m X59 X62) hn (e55 n m hn prv X59 X62 h59 h62) t ht

theorem e57 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 57) t = true ↔ F57 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F57
  rw [tb_and n 3 m TT prv 57 50 54 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e50 n m hn prv t ht, e54 n m hn prv X59 X62 h59 h62 t ht]

theorem e58 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 58) t = true ↔ F58 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F58
  rw [tb_ex n 3 m TT prv 58 3 57 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 57) s) (F57 n m X59 X62) hn (e57 n m hn prv X59 X62 h59 h62) t ht

theorem e59 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 59) t = true ↔ F59 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F59
  rw [tb_or n 3 m TT prv 59 48 58 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, e48 n m hn prv t ht, e58 n m hn prv X59 X62 h59 h62 t ht]

theorem e60 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 60) t = true ↔ F60 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F60
  rw [tb_and n 3 m TT prv 60 50 56 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e50 n m hn prv t ht, e56 n m hn prv X59 X62 h59 h62 t ht]

theorem e61 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 61) t = true ↔ F61 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F61
  rw [tb_ex n 3 m TT prv 61 3 60 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 60) s) (F60 n m X59 X62) hn (e60 n m hn prv X59 X62 h59 h62) t ht

theorem e62 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 62) t = true ↔ F62 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F62
  rw [tb_or n 3 m TT prv 62 1 61 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, e1 n m hn prv t ht, e61 n m hn prv X59 X62 h59 h62 t ht]

theorem e63 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 63) t = true ↔ F63 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F63
  rw [tb_and n 3 m TT prv 63 1 59 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e1 n m hn prv t ht, e59 n m hn prv X59 X62 h59 h62 t ht]

theorem e64 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (X59 : ℕ → ℕ → ℕ → Prop) (X62 : ℕ → ℕ → ℕ → Prop)
    (h59 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 59) t = true ↔ X59 (dig n t 1) (dig n t 2) (dig n t 3)))
    (h62 : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 62) t = true ↔ X62 (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 64) t = true ↔ F64 n m X59 X62 (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F64
  rw [tb_not n 3 m TT prv 64 63 (by decide) (by decide) rfl rfl t ht, bnot_iff, e63 n m hn prv X59 X62 h59 h62 t ht]

theorem P16 (n m x1 x2 x3 : ℕ) : F16 n m x1 x2 x3 ↔ ∀ u v : ℕ, u < n → v < n → u ≠ x1 → v ≠ x1 →
    adj m x1 u = false → adj m x1 v = false → adj m u v = false := by
  unfold F16 F15 F14 F13 F12 F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    by_contra hc
    exact h ⟨u, hu, v, hv, by simpa using hc, ⟨fun e => hux e.symm, by simp [hxu]⟩, fun e => hvx e.symm, by simp [hxv]⟩
  · rintro h ⟨u, hu, v, hv, huv, ⟨h1, h2⟩, h3, h4⟩
    have := h u v hu hv (fun e => h1 e.symm) (fun e => h3 e.symm) (by simpa using h2) (by simpa using h4)
    rw [this] at huv
    exact absurd huv (by decide)

theorem P31 (n m x1 x2 x3 : ℕ) : F31 n m x1 x2 x3 ↔ ∀ u v : ℕ, u < n → v < n → u ≠ x2 → v ≠ x2 →
    adj m x2 u = false → adj m x2 v = false → adj m u v = false := by
  unfold F31 F30 F29 F28 F27 F26 F25 F24 F23 F22 F21 F20 F19 F18 F11 F8
  constructor
  · intro h u v hu hv hux hvx hxu hxv
    by_contra hc
    exact h ⟨u, hu, v, hv, by simpa using hc, ⟨fun e => hux e.symm, by simp [hxu]⟩, fun e => hvx e.symm, by simp [hxv]⟩
  · rintro h ⟨u, hu, v, hv, huv, ⟨h1, h2⟩, h3, h4⟩
    have := h u v hu hv (fun e => h1 e.symm) (fun e => h3 e.symm) (by simpa using h2) (by simpa using h4)
    rw [this] at huv
    exact absurd huv (by decide)

def PP (n m x : ℕ) : Prop := ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    adj m x u = false → adj m x v = false → adj m u v = false

def NN (n m x : ℕ) : Prop := ∃ a : ℕ, a < n ∧ PP n m a ∧ (∀ u : ℕ, u < a → ¬ PP n m u) ∧ adj m a x = true

theorem PQ16 (n m x1 x2 x3 : ℕ) : F16 n m x1 x2 x3 ↔ PP n m x1 := P16 n m x1 x2 x3

theorem PQ31 (n m x1 x2 x3 : ℕ) : F31 n m x1 x2 x3 ↔ PP n m x2 := P31 n m x1 x2 x3

theorem N34 (n m x1 x2 x3 : ℕ) (h1 : x1 < n) : F34 n m x1 x2 x3 ↔ ∀ u, u < x1 → ¬ PP n m u := by
  unfold F34 F33 F32 F17
  constructor
  · intro h u hu hP
    exact h ⟨u, by omega, hu, (PQ31 n m x1 u x3).2 hP⟩
  · rintro h ⟨v, hv, hlt, h31⟩
    exact h v hlt ((PQ31 n m x1 v x3).1 h31)

theorem N35 (n m x1 x2 x3 : ℕ) (h1 : x1 < n) :
    F35 n m x1 x2 x3 ↔ PP n m x1 ∧ ∀ u, u < x1 → ¬ PP n m u := by
  unfold F35
  exact and_congr (PQ16 n m x1 x2 x3) (N34 n m x1 x2 x3 h1)

theorem N37 (n m x1 x2 x3 : ℕ) : F37 n m x1 x2 x3 ↔ NN n m x2 := by
  unfold F37 F36 NN
  apply exists_congr; intro a
  constructor
  · rintro ⟨ha, hadj, h35⟩
    have := (N35 n m a x2 x3 ha).1 h35
    exact ⟨ha, this.1, this.2, hadj⟩
  · rintro ⟨ha, hP, hmin, hadj⟩
    exact ⟨ha, hadj, (N35 n m a x2 x3 ha).2 ⟨hP, hmin⟩⟩

theorem N42 (n m x1 x2 x3 : ℕ) (h2 : x2 < n) :
    F42 n m x1 x2 x3 ↔ PP n m x2 ∧ ∀ u, u < x2 → ¬ PP n m u := by
  unfold F42 F41 F40 F39 F38
  refine and_congr (PQ31 n m x1 x2 x3) ?_
  constructor
  · intro h u hu hP
    exact h ⟨u, by omega, (PQ16 n m u x2 x3).2 hP, hu⟩
  · rintro h ⟨v, hv, h16, hlt⟩
    exact h v hlt ((PQ16 n m v x2 x3).1 h16)

theorem N44 (n m x1 x2 x3 : ℕ) : F44 n m x1 x2 x3 ↔ NN n m x1 := by
  unfold F44 F43 NN
  apply exists_congr; intro a
  constructor
  · rintro ⟨ha, hadj, h42⟩
    have := (N42 n m x1 a x3 ha).1 h42
    exact ⟨ha, this.1, this.2, hadj⟩
  · rintro ⟨ha, hP, hmin, hadj⟩
    exact ⟨ha, hadj, (N42 n m x1 a x3 ha).2 ⟨hP, hmin⟩⟩

theorem N46 (n m x1 x2 x3 : ℕ) : F46 n m x1 x2 x3 ↔ NN n m x3 := by
  unfold F46 F45 NN
  apply exists_congr; intro a
  constructor
  · rintro ⟨ha, hadj, h35⟩
    have := (N35 n m a x2 x3 ha).1 h35
    exact ⟨ha, this.1, this.2, hadj⟩
  · rintro ⟨ha, hP, hmin, hadj⟩
    exact ⟨ha, hadj, (N35 n m a x2 x3 ha).2 ⟨hP, hmin⟩⟩

theorem N48 (n m x1 x2 x3 : ℕ) : F48 n m x1 x2 x3 ↔ adj m x1 x2 = true ∧ NN n m x1 ∧ NN n m x2 := by
  unfold F48 F47 F3
  constructor
  · rintro ⟨h37, h3, h44⟩
    exact ⟨h3, (N44 n m x1 x2 x3).1 h44, (N37 n m x1 x2 x3).1 h37⟩
  · rintro ⟨h3, h44, h37⟩
    exact ⟨(N37 n m x1 x2 x3).2 h37, h3, (N44 n m x1 x2 x3).2 h44⟩

theorem N50 (n m x1 x2 x3 : ℕ) : F50 n m x1 x2 x3 ↔ adj m x2 x3 = true ∧ NN n m x3 ∧ NN n m x2 := by
  unfold F50 F49 F11
  constructor
  · rintro ⟨h37, h11, h46⟩
    exact ⟨h11, (N46 n m x1 x2 x3).1 h46, (N37 n m x1 x2 x3).1 h37⟩
  · rintro ⟨h11, h46, h37⟩
    exact ⟨(N37 n m x1 x2 x3).2 h37, h11, (N46 n m x1 x2 x3).2 h46⟩


theorem dec3 (n t : ℕ) (hn : 1 ≤ n) (ht : t < n ^ 3) :
    t = dig n t 1 + dig n t 2 * n + dig n t 3 * n ^ 2 := by
  have hn0 : 0 < n := by omega
  have h3 : t / n ^ 2 < n := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = n * n ^ 2 := by ring
  have d1 : dig n t 1 = t % n := by simp [dig]
  have d2 : dig n t 2 = t / n % n := by simp [dig]
  have d3 : dig n t 3 = t / n ^ 2 := by simp [dig, Nat.mod_eq_of_lt h3]
  rw [d1, d2, d3]
  have e1 := Nat.mod_add_div t n
  have e2 := Nat.mod_add_div (t / n) n
  rw [Nat.div_div_eq_div_mul, ← pow_two] at e2
  calc t = t % n + n * (t / n) := e1.symm
    _ = t % n + n * (t / n % n + n * (t / n ^ 2)) := by rw [e2]
    _ = t % n + t / n % n * n + t / n ^ 2 * n ^ 2 := by ring

theorem S59 (n m : ℕ) (X59 X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) :
    F59 n m X59 X62 x1 x2 x3 ↔ (adj m x1 x2 = true ∧ NN n m x1 ∧ NN n m x2) ∨
      ∃ z, z < n ∧ adj m x2 z = true ∧ NN n m z ∧ NN n m x2 ∧ X62 x1 z z := by
  unfold F59 F58 F57 F54 F53 F51 F23
  rw [N48]
  apply or_congr_right
  apply exists_congr; intro z
  apply and_congr_right; intro hz
  rw [N50]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, v, hv, rfl, hX⟩
    exact ⟨h1, h2, h3, hX⟩
  · rintro ⟨h1, h2, h3, hX⟩
    exact ⟨⟨h1, h2, h3⟩, z, hz, rfl, hX⟩

theorem S62 (n m : ℕ) (X59 X62 : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) :
    F62 n m X59 X62 x1 x2 x3 ↔ x1 = x2 ∨
      ∃ z, z < n ∧ adj m x2 z = true ∧ NN n m z ∧ NN n m x2 ∧ X59 x1 z z := by
  unfold F62 F61 F60 F56 F55 F52 F23 F1
  apply or_congr_right
  apply exists_congr; intro z
  apply and_congr_right; intro hz
  rw [N50]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, v, hv, rfl, hX⟩
    exact ⟨h1, h2, h3, hX⟩
  · rintro ⟨h1, h2, h3, hX⟩
    exact ⟨⟨h1, h2, h3⟩, z, hz, rfl, hX⟩

abbrev RR (n m u v : ℕ) : Prop := u < n ∧ v < n ∧ adj m u v = true ∧ NN n m u ∧ NN n m v

abbrev WW (n m k par x y : ℕ) : Prop := ∃ l : ℕ, l ≤ k ∧ l % 2 = par ∧
    ∃ w : ℕ → ℕ, w 0 = x ∧ w l = y ∧ ∀ i : ℕ, i < l → RR n m (w i) (w (i + 1))

theorem walk_last (Rr : ℕ → ℕ → Prop) (l x y : ℕ) :
    (∃ w : ℕ → ℕ, w 0 = x ∧ w (l + 1) = y ∧ ∀ i, i < l + 1 → Rr (w i) (w (i + 1))) ↔
    ∃ z, (∃ w : ℕ → ℕ, w 0 = x ∧ w l = z ∧ ∀ i, i < l → Rr (w i) (w (i + 1))) ∧ Rr z y := by
  constructor
  · rintro ⟨w, h0, hl, hs⟩
    refine ⟨w l, ⟨w, h0, rfl, fun i hi => hs i (by omega)⟩, ?_⟩
    rw [← hl]
    exact hs l (by omega)
  · rintro ⟨z, ⟨w, h0, hl, hs⟩, hz⟩
    refine ⟨fun i => if i ≤ l then w i else y, ?_, ?_, ?_⟩
    · show (if 0 ≤ l then w 0 else y) = x
      rw [if_pos (Nat.zero_le _), h0]
    · show (if l + 1 ≤ l then w (l + 1) else y) = y
      rw [if_neg (by omega)]
    · intro i hi
      show Rr (if i ≤ l then w i else y) (if i + 1 ≤ l then w (i + 1) else y)
      by_cases h : i < l
      · rw [if_pos (by omega), if_pos (by omega)]
        exact hs i h
      · rw [if_pos (by omega), if_neg (by omega)]
        have e : i = l := by omega
        rw [e, hl]
        exact hz

theorem WW_refl (n m k x : ℕ) : WW n m k 0 x x :=
  ⟨0, Nat.zero_le _, rfl, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem WW_zero0 (n m x y : ℕ) : WW n m 0 0 x y ↔ x = y := by
  constructor
  · rintro ⟨l, hl, _, w, h0, hw, _⟩
    obtain rfl : l = 0 := by omega
    exact h0.symm.trans hw
  · rintro rfl
    exact WW_refl n m 0 x

theorem WW_succ1 (n m k x y : ℕ) : WW n m (k + 1) 1 x y ↔ ∃ z, WW n m k 0 x z ∧ RR n m z y := by
  constructor
  · rintro ⟨l, hl, hpar, hw⟩
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    obtain ⟨z, hz, hR⟩ := (walk_last (RR n m) l' x y).1 hw
    exact ⟨z, ⟨l', by omega, by omega, hz⟩, hR⟩
  · rintro ⟨z, ⟨l', hl', hpar, hz⟩, hR⟩
    exact ⟨l' + 1, by omega, by omega, (walk_last (RR n m) l' x y).2 ⟨z, hz, hR⟩⟩

theorem WW_succ0 (n m k x y : ℕ) : WW n m (k + 1) 0 x y ↔ x = y ∨ ∃ z, WW n m k 1 x z ∧ RR n m z y := by
  constructor
  · rintro ⟨l, hl, hpar, hw⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · obtain ⟨w, h0, hl0, _⟩ := hw
      exact Or.inl (h0.symm.trans hl0)
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      obtain ⟨z, hz, hR⟩ := (walk_last (RR n m) l' x y).1 hw
      exact Or.inr ⟨z, ⟨l', by omega, by omega, hz⟩, hR⟩
  · rintro (rfl | ⟨z, ⟨l', hl', hpar, hz⟩, hR⟩)
    · exact WW_refl n m (k + 1) x
    · exact ⟨l' + 1, by omega, by omega, (walk_last (RR n m) l' x y).2 ⟨z, hz, hR⟩⟩

theorem walk_bits (n m : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) : ∀ t, t < n ^ 3 →
    (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 59) t = true ↔ WW n m k 1 (dig n t 1) (dig n t 2)) ∧
    (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 62) t = true ↔ WW n m k 0 (dig n t 1) (dig n t 2)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro t ht
    have hd1 := dig_lt n t 1 hn
    have hd2 := dig_lt n t 2 hn
    have h62 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (TT.map fun _ => (0 : ℕ)) 62) s = true ↔
        (fun _ _ _ => False : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) := by
      intro s _; rw [getRel_zeros]; simp
    have h59 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (TT.map fun _ => (0 : ℕ)) 59) s = true ↔
        (fun _ _ _ => False : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) := by
      intro s _; rw [getRel_zeros]; simp
    rw [show iter n 3 m TT 1 (TT.map fun _ => 0) =
      PEqualNP.UniformTemplate.round n 3 m TT (TT.map fun _ => 0) from rfl]
    refine ⟨(e59 n m hn _ (fun _ _ _ => False) (fun _ _ _ => False) h59 h62 t ht).trans ((S59 n m _ _ _ _ _).trans ?_),
      (e62 n m hn _ (fun _ _ _ => False) (fun _ _ _ => False) h59 h62 t ht).trans ((S62 n m _ _ _ _ _).trans ?_)⟩
    · refine Iff.trans ?_ (WW_succ1 n m 0 _ _).symm
      constructor
      · rintro (⟨ha, hN1, hN2⟩ | ⟨z, _, _, _, _, hF⟩)
        · exact ⟨dig n t 1, WW_refl n m 0 _, hd1, hd2, ha, hN1, hN2⟩
        · exact False.elim hF
      · rintro ⟨z, hz, hR⟩
        rw [WW_zero0] at hz
        subst hz
        exact Or.inl ⟨hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
    · refine Iff.trans ?_ (WW_succ0 n m 0 _ _).symm
      apply or_congr_right
      constructor
      · rintro ⟨z, _, _, _, _, hF⟩
        exact False.elim hF
      · rintro ⟨z, hz, _⟩
        exact absurd hz (by rintro ⟨l, hl, hp, _⟩; omega)
  | succ k hk ih =>
    intro t ht
    have hd1 := dig_lt n t 1 hn
    have hd2 := dig_lt n t 2 hn
    have h62 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 62) s = true ↔
        (fun a b _ => WW n m k 0 a b : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) :=
      fun s hs => (ih s hs).2
    have h59 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 59) s = true ↔
        (fun a b _ => WW n m k 1 a b : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) :=
      fun s hs => (ih s hs).1
    rw [iter_succ']
    refine ⟨(e59 n m hn _ (fun a b _ => WW n m k 1 a b) (fun a b _ => WW n m k 0 a b) h59 h62 t ht).trans ((S59 n m _ _ _ _ _).trans ?_),
      (e62 n m hn _ (fun a b _ => WW n m k 1 a b) (fun a b _ => WW n m k 0 a b) h59 h62 t ht).trans ((S62 n m _ _ _ _ _).trans ?_)⟩
    · refine Iff.trans ?_ (WW_succ1 n m k _ _).symm
      constructor
      · rintro (⟨ha, hN1, hN2⟩ | ⟨z, hz, ha, hNz, hN2, hW⟩)
        · exact ⟨dig n t 1, WW_refl n m k _, hd1, hd2, ha, hN1, hN2⟩
        · exact ⟨z, hW, hz, hd2, by rw [adj_symm]; exact ha, hNz, hN2⟩
      · rintro ⟨z, hW, hz, -, ha, hNz, hN2⟩
        exact Or.inr ⟨z, hz, by rw [adj_symm]; exact ha, hNz, hN2, hW⟩
    · refine Iff.trans ?_ (WW_succ0 n m k _ _).symm
      apply or_congr_right
      constructor
      · rintro ⟨z, hz, ha, hNz, hN2, hW⟩
        exact ⟨z, hW, hz, hd2, by rw [adj_symm]; exact ha, hNz, hN2⟩
      · rintro ⟨z, hW, hz, -, ha, hNz, hN2⟩
        exact ⟨z, hz, by rw [adj_symm]; exact ha, hNz, hN2, hW⟩

theorem bit64 (n m : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (ht : t < n ^ 3) :
    Nat.testBit (getRel (iter n 3 m TT (k + 1) (TT.map fun _ => 0)) 64) t = true ↔
      ¬ (dig n t 1 = dig n t 2 ∧ WW n m (k + 1) 1 (dig n t 1) (dig n t 2)) := by
  have h62 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 62) s = true ↔
      (fun a b _ => WW n m k 0 a b : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) :=
    fun s hs => (walk_bits n m hn k hk s hs).2
  have h59 : ∀ s, s < n ^ 3 → (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 59) s = true ↔
      (fun a b _ => WW n m k 1 a b : ℕ → ℕ → ℕ → Prop) (dig n s 1) (dig n s 2) (dig n s 3)) :=
    fun s hs => (walk_bits n m hn k hk s hs).1
  have hw := (walk_bits n m hn (k + 1) (by omega) t ht).1
  rw [iter_succ'] at hw ⊢
  rw [e64 n m hn _ (fun a b _ => WW n m k 1 a b) (fun a b _ => WW n m k 0 a b) h59 h62 t ht, ← hw, e59 n m hn _ (fun a b _ => WW n m k 1 a b) (fun a b _ => WW n m k 0 a b) h59 h62 t ht]
  all_goals exact Iff.rfl

theorem dig_pair (n x : ℕ) (hx : x < n) : dig n (x + x * n) 1 = x ∧ dig n (x + x * n) 2 = x := by
  have hn : 0 < n := by omega
  constructor
  · simp [dig, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · simp only [dig, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hx]

theorem pair_lt (n x : ℕ) (hn : 1 ≤ n) (hx : x < n) : x + x * n < n ^ 3 := by
  have h1 : (x + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hx
  have h2 : n * n ≤ n ^ 3 := by
    have e : n ^ 3 = n * n * n := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ hn
  nlinarith [h1, h2]

theorem short_odd :
  ∀ (n : ℕ) (R : ℕ → ℕ → Prop), (∀ u v : ℕ, R u v → u < n ∧ v < n) →
    ∀ (l : ℕ) (w : ℕ → ℕ), l % 2 = 1 → w 0 = w l → (∀ i : ℕ, i < l → R (w i) (w (i + 1))) →
    ∃ (l2 : ℕ) (w2 : ℕ → ℕ), l2 ≤ n ∧ l2 % 2 = 1 ∧ w2 0 = w2 l2 ∧ ∀ i : ℕ, i < l2 → R (w2 i) (w2 (i + 1)) := by
  intro n R hR l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro w hl hw hstep
    by_cases hln : l ≤ n
    · exact ⟨l, w, hln, hl, hw, hstep⟩
    · push_neg at hln
      have hlt : ∀ k, k < l → w k < n := fun k hk => (hR _ _ (hstep k hk)).1
      obtain ⟨i, j, hij, hjl, hwij⟩ : ∃ i j, i < j ∧ j < l ∧ w i = w j := by
        obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun k : Fin l => (⟨w k, hlt k k.isLt⟩ : Fin n)) (by simpa using hln)
        have he' : w x = w y := congrArg Fin.val he
        have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hxy' with h | h
        · exact ⟨x, y, h, y.isLt, he'⟩
        · exact ⟨y, x, h, x.isLt, he'.symm⟩
      rcases (show (j - i) % 2 = 1 ∨ (l - (j - i)) % 2 = 1 by omega) with h | h
      · refine ih (j - i) (by omega) (fun k => w (i + k)) h ?_ ?_
        · show w (i + 0) = w (i + (j - i))
          have e : i + (j - i) = j := by omega
          rw [Nat.add_zero, e]
          exact hwij
        · intro k hk
          exact hstep (i + k) (by omega)
      · refine ih (l - (j - i)) (by omega) (fun k => if k < i then w k else w (k + (j - i))) h ?_ ?_
        · show (if 0 < i then w 0 else w (0 + (j - i))) =
            (if l - (j - i) < i then w (l - (j - i)) else w (l - (j - i) + (j - i)))
          have e : l - (j - i) + (j - i) = l := by omega
          rw [if_neg (show ¬(l - (j - i) < i) by omega), e, ← hw]
          by_cases h0 : 0 < i
          · rw [if_pos h0]
          · rw [if_neg h0]
            have e0 : i = 0 := by omega
            subst e0
            rw [Nat.zero_add, Nat.sub_zero]
            exact hwij.symm
        · intro k hk
          show R (if k < i then w k else w (k + (j - i))) (if k + 1 < i then w (k + 1) else w (k + 1 + (j - i)))
          by_cases h1 : k + 1 < i
          · rw [if_pos (show k < i by omega), if_pos h1]
            exact hstep k (by omega)
          · by_cases h2 : k < i
            · rw [if_pos h2, if_neg h1]
              have e : k + 1 + (j - i) = j := by omega
              have e2 : i = k + 1 := by omega
              rw [e, ← hwij, e2]
              exact hstep k (by omega)
            · rw [if_neg h2, if_neg h1]
              have e : k + 1 + (j - i) = k + (j - i) + 1 := by omega
              rw [e]
              exact hstep _ (by omega)

abbrev Wk (Rr : ℕ → ℕ → Prop) (l x y : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, w 0 = x ∧ w l = y ∧ ∀ i, i < l → Rr (w i) (w (i + 1))

theorem Wk_nil (Rr : ℕ → ℕ → Prop) (x : ℕ) : Wk Rr 0 x x :=
  ⟨fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

theorem Wk_snoc {Rr : ℕ → ℕ → Prop} {l x y z : ℕ} (h : Wk Rr l x y) (hr : Rr y z) : Wk Rr (l + 1) x z :=
  (walk_last Rr l x z).2 ⟨y, h, hr⟩

theorem Wk_append {Rr : ℕ → ℕ → Prop} {a x y : ℕ} (ha : Wk Rr a x y) (b : ℕ) :
    ∀ z, Wk Rr b y z → Wk Rr (a + b) x z := by
  induction b with
  | zero =>
    rintro z ⟨w, h0, hw, _⟩
    have e : y = z := h0.symm.trans hw
    subst e
    exact ha
  | succ b ih =>
    intro z hb
    obtain ⟨z', hz', hr⟩ := (walk_last Rr b y z).1 hb
    exact Wk_snoc (ih z' hz') hr

theorem Wk_rev {Rr : ℕ → ℕ → Prop} (hs : ∀ a b, Rr a b → Rr b a) {l x y : ℕ} (h : Wk Rr l x y) :
    Wk Rr l y x := by
  obtain ⟨w, h0, hw, hst⟩ := h
  refine ⟨fun i => w (l - i), ?_, ?_, ?_⟩
  · show w (l - 0) = y
    rw [Nat.sub_zero, hw]
  · show w (l - l) = x
    rw [Nat.sub_self, h0]
  · intro i hi
    show Rr (w (l - i)) (w (l - (i + 1)))
    have e : l - i = (l - (i + 1)) + 1 := by omega
    rw [e]
    exact hs _ _ (hst _ (by omega))

theorem ans_iff (n m : ℕ) (hn : 1 ≤ n) : answer n 3 m TT = true ↔
    ¬ ∃ x l : ℕ, x < n ∧ l ≤ 64 * n ^ 3 ∧ l % 2 = 1 ∧
      ∃ w : ℕ → ℕ, w 0 = x ∧ w l = x ∧ ∀ i : ℕ, i < l → RR n m (w i) (w (i + 1)) := by
  have hl : TT.length = 64 := rfl
  have hK : 2 ≤ 64 * n ^ 3 := by
    have := Nat.one_le_pow 3 n hn
    omega
  obtain ⟨k, hk⟩ : ∃ k, 64 * n ^ 3 = k + 1 := ⟨64 * n ^ 3 - 1, by omega⟩
  have hk1 : 1 ≤ k := by omega
  unfold answer
  dsimp only
  rw [hl, hk, beq_iff_eq, full_iff _ _ (iter_lt n 3 m TT _ _
    (fun i => by rw [getRel_zeros]; exact Nat.two_pow_pos _) 64)]
  constructor
  · rintro h ⟨x, l, hx, hlK, hpar, w, h0, hw, hs⟩
    have ht := pair_lt n x hn hx
    have hb := (bit64 n m hn k hk1 _ ht).1 (h _ ht)
    rw [(dig_pair n x hx).1, (dig_pair n x hx).2] at hb
    exact hb ⟨rfl, l, hlK, hpar, w, h0, hw, hs⟩
  · intro h t ht
    rw [bit64 n m hn k hk1 t ht]
    rintro ⟨heq, l, hlK, hpar, w, h0, hw, hs⟩
    exact h ⟨dig n t 1, l, dig_lt n t 1 hn, hlK, hpar, w, h0, by rw [heq]; exact hw, hs⟩

theorem main :
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 59, PEqualNP.UniformTemplate.Rule.and 23 51, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 23 52, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 50 54, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.ex 3 60, PEqualNP.UniformTemplate.Rule.or 1 61, PEqualNP.UniformTemplate.Rule.and 1 59, PEqualNP.UniformTemplate.Rule.not 63]
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → N u → N v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) := by
  intro n m hn
  dsimp only
  show answer n 3 m TT = true ↔ _
  rw [ans_iff n m hn]
  have hsym : ∀ a b, RR n m a b → RR n m b a := fun a b h =>
    ⟨h.2.1, h.1, by rw [adj_symm]; exact h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩
  constructor
  · intro hno
    have hn3 : n ≤ 64 * n ^ 3 := by
      have : n ≤ n ^ 3 := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
      omega
    have hodd : ∀ l x, l % 2 = 1 → ¬ Wk (RR n m) l x x := by
      rintro l x hl ⟨w, h0, hw, hs⟩
      obtain ⟨l2, w2, hl2, hp2, he2, hs2⟩ :=
        short_odd n (RR n m) (fun u v h => ⟨h.1, h.2.1⟩) l w hl (h0.trans hw.symm) hs
      exact hno ⟨w2 0, l2, (hs2 0 (by omega)).1, le_trans hl2 hn3, hp2, w2, rfl, he2.symm, hs2⟩
    classical
    have hex : ∀ u, ∃ r, ∃ l, Wk (RR n m) l r u := fun u => ⟨u, 0, Wk_nil (RR n m) u⟩
    refine ⟨fun u => decide (∃ l, l % 2 = 1 ∧ Wk (RR n m) l (Nat.find (hex u)) u), ?_⟩
    intro u v hu hv hNu hNv hadj
    have hR : RR n m u v := ⟨hu, hv, hadj, hNu, hNv⟩
    have hR' : RR n m v u := hsym u v hR
    have hroot : Nat.find (hex u) = Nat.find (hex v) := by
      apply le_antisymm
      · obtain ⟨l, hw⟩ := Nat.find_spec (hex v)
        exact Nat.find_min' (hex u) ⟨l + 1, Wk_snoc hw hR'⟩
      · obtain ⟨l, hw⟩ := Nat.find_spec (hex u)
        exact Nat.find_min' (hex v) ⟨l + 1, Wk_snoc hw hR⟩
    obtain ⟨lu, hwu⟩ := Nat.find_spec (hex u)
    beta_reduce
    rw [hroot] at hwu ⊢
    generalize Nat.find (hex v) = r at hwu ⊢
    intro hc
    rw [decide_eq_decide] at hc
    by_cases hU : ∃ l, l % 2 = 1 ∧ Wk (RR n m) l r u
    · obtain ⟨a, ha, hA⟩ := hU
      obtain ⟨b, hb, hB⟩ := hc.1 ⟨a, ha, hA⟩
      exact hodd (a + 1 + b) r (by omega) (Wk_append (Wk_snoc hA hR) b r (Wk_rev hsym hB))
    · have hev : lu % 2 = 0 := by
        by_contra h
        exact hU ⟨lu, by omega, hwu⟩
      exact hU (hc.2 ⟨lu + 1, by omega, Wk_snoc hwu hR⟩)
  · rintro ⟨c, hc⟩ ⟨x, l, hx, hlK, hpar, w, h0, hw, hs⟩
    have key : ∀ i, i ≤ l → (c (w i) = c x ↔ i % 2 = 0) := by
      intro i
      induction i with
      | zero => intro _; rw [h0]; simp
      | succ i ih =>
        intro hi
        have hR := hs i (by omega)
        have hne : c (w i) ≠ c (w (i + 1)) := hc _ _ hR.1 hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hR.2.2.1
        have ih' := ih (by omega)
        constructor
        · intro h
          by_contra hodd'
          have : c (w i) = c x := ih'.2 (by omega)
          exact hne (this.trans h.symm)
        · intro h
          have hi' : ¬ (c (w i) = c x) := fun h' => by have := ih'.1 h'; omega
          revert hne hi'
          cases c (w i) <;> cases c (w (i + 1)) <;> cases c x <;> simp
    have := (key l le_rfl).1 (by rw [hw])
    omega

end PEqualNP.Outside.L_lib_25336_aux

theorem PEqualNP.Outside.L_lib_25336 :
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 59, PEqualNP.UniformTemplate.Rule.and 23 51, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 23 52, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 50 54, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.ex 3 60, PEqualNP.UniformTemplate.Rule.or 1 61, PEqualNP.UniformTemplate.Rule.and 1 59, PEqualNP.UniformTemplate.Rule.not 63]
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      ∃ c : ℕ → Bool, ∀ u v : ℕ, u < n → v < n → N u → N v → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) := by
  exact PEqualNP.Outside.L_lib_25336_aux.main
