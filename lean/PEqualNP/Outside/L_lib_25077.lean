import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25077_aux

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

def F1 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := P x1 x2 x3
def F2 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := x1 = x2
def F3 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F1 n m P x1 x2 x3 ∧ F2 n m P x1 x2 x3
def F4 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F3 n m P v x2 x3
def F5 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := x1 = x3
def F6 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F1 n m P x1 x2 x3 ∧ F5 n m P x1 x2 x3
def F7 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F6 n m P v x2 x3
def F8 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := adj m x1 x2 = true
def F9 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F4 n m P x1 x2 x3
def F10 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := x3 < x2
def F11 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := adj m x1 x3 = true
def F12 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F7 n m P x1 x2 x3
def F13 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := x2 < x3
def F14 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F8 n m P x1 x2 x3 ∧ F13 n m P x1 x2 x3
def F15 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F9 n m P x1 x2 x3 ∧ F14 n m P x1 x2 x3
def F16 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F15 n m P x1 v x3
def F17 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F10 n m P x1 x2 x3 ∧ F11 n m P x1 x2 x3
def F18 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F12 n m P x1 x2 x3 ∧ F17 n m P x1 x2 x3
def F19 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F16 n m P x1 x2 x3 ∧ F18 n m P x1 x2 x3
def F20 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F19 n m P x1 x2 v
def F21 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F8 n m P x1 x2 x3 ∧ F9 n m P x1 x2 x3
def F22 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F20 n m P x1 x2 x3 ∧ F21 n m P x1 x2 x3
def F23 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F22 n m P x1 v x3
def F24 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F23 n m P x1 x2 x3
def F25 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F1 n m P x1 x2 x3 ∨ F24 n m P x1 x2 x3
def F26 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F1 n m P x1 x2 x3
def F27 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := F25 n m P x1 x2 x3 ∧ F26 n m P x1 x2 x3
def F28 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F27 n m P x1 x2 v
def F29 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F28 n m P x1 v x3
def F30 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F29 n m P v x2 x3
def F31 (n m : ℕ) (P : ℕ → ℕ → ℕ → Prop) (x1 x2 x3 : ℕ) : Prop := ¬ F30 n m P x1 x2 x3

abbrev TT : List Rule := [Rule.prev 25, Rule.eq 1 2, Rule.and 1 2, Rule.ex 1 3, Rule.eq 1 3, Rule.and 1 5, Rule.ex 1 6, Rule.E 1 2, Rule.not 4, Rule.lt 3 2, Rule.E 1 3, Rule.not 7, Rule.lt 2 3, Rule.and 8 13, Rule.and 9 14, Rule.ex 2 15, Rule.and 10 11, Rule.and 12 17, Rule.and 16 18, Rule.ex 3 19, Rule.and 8 9, Rule.and 20 21, Rule.ex 2 22, Rule.not 23, Rule.or 1 24, Rule.not 1, Rule.and 25 26, Rule.ex 3 27, Rule.ex 2 28, Rule.ex 1 29, Rule.not 30]

theorem e1 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 1) t = true ↔ F1 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F1
  rw [tb_prev n 3 m TT prv 1 25 (by decide) (by decide) rfl t]
  exact hP t ht

theorem e2 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 2) t = true ↔ F2 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F2
  rw [tb_eq n 3 m TT prv 2 1 2 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e3 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 3) t = true ↔ F3 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F3
  rw [tb_and n 3 m TT prv 3 1 2 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e1 n m hn prv P hP t ht, e2 n m hn prv P hP t ht]

theorem e4 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 4) t = true ↔ F4 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F4
  rw [tb_ex n 3 m TT prv 4 1 3 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 3) s) (F3 n m P) hn (e3 n m hn prv P hP) t ht

theorem e5 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 5) t = true ↔ F5 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F5
  rw [tb_eq n 3 m TT prv 5 1 3 (by decide) (by decide) rfl t ht, beq_iff_eq]

theorem e6 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 6) t = true ↔ F6 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F6
  rw [tb_and n 3 m TT prv 6 1 5 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e1 n m hn prv P hP t ht, e5 n m hn prv P hP t ht]

theorem e7 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 7) t = true ↔ F7 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F7
  rw [tb_ex n 3 m TT prv 7 1 6 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 6) s) (F6 n m P) hn (e6 n m hn prv P hP) t ht

theorem e8 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 8) t = true ↔ F8 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F8
  rw [tb_E n 3 m TT prv 8 1 2 (by decide) (by decide) rfl t ht]

theorem e9 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 9) t = true ↔ F9 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F9
  rw [tb_not n 3 m TT prv 9 4 (by decide) (by decide) rfl rfl t ht, bnot_iff, e4 n m hn prv P hP t ht]

theorem e10 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 10) t = true ↔ F10 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F10
  rw [tb_lt n 3 m TT prv 10 3 2 (by decide) (by decide) rfl t ht, decide_eq_true_eq]

theorem e11 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 11) t = true ↔ F11 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F11
  rw [tb_E n 3 m TT prv 11 1 3 (by decide) (by decide) rfl t ht]

theorem e12 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 12) t = true ↔ F12 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F12
  rw [tb_not n 3 m TT prv 12 7 (by decide) (by decide) rfl rfl t ht, bnot_iff, e7 n m hn prv P hP t ht]

theorem e13 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 13) t = true ↔ F13 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F13
  rw [tb_lt n 3 m TT prv 13 2 3 (by decide) (by decide) rfl t ht, decide_eq_true_eq]

theorem e14 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 14) t = true ↔ F14 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F14
  rw [tb_and n 3 m TT prv 14 8 13 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e8 n m hn prv P hP t ht, e13 n m hn prv P hP t ht]

theorem e15 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 15) t = true ↔ F15 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F15
  rw [tb_and n 3 m TT prv 15 9 14 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e9 n m hn prv P hP t ht, e14 n m hn prv P hP t ht]

theorem e16 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 16) t = true ↔ F16 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F16
  rw [tb_ex n 3 m TT prv 16 2 15 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 15) s) (F15 n m P) hn (e15 n m hn prv P hP) t ht

theorem e17 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 17) t = true ↔ F17 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F17
  rw [tb_and n 3 m TT prv 17 10 11 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e10 n m hn prv P hP t ht, e11 n m hn prv P hP t ht]

theorem e18 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 18) t = true ↔ F18 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F18
  rw [tb_and n 3 m TT prv 18 12 17 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e12 n m hn prv P hP t ht, e17 n m hn prv P hP t ht]

theorem e19 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 19) t = true ↔ F19 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F19
  rw [tb_and n 3 m TT prv 19 16 18 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e16 n m hn prv P hP t ht, e18 n m hn prv P hP t ht]

theorem e20 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 20) t = true ↔ F20 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F20
  rw [tb_ex n 3 m TT prv 20 3 19 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 19) s) (F19 n m P) hn (e19 n m hn prv P hP) t ht

theorem e21 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 21) t = true ↔ F21 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F21
  rw [tb_and n 3 m TT prv 21 8 9 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e8 n m hn prv P hP t ht, e9 n m hn prv P hP t ht]

theorem e22 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 22) t = true ↔ F22 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F22
  rw [tb_and n 3 m TT prv 22 20 21 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e20 n m hn prv P hP t ht, e21 n m hn prv P hP t ht]

theorem e23 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 23) t = true ↔ F23 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F23
  rw [tb_ex n 3 m TT prv 23 2 22 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 22) s) (F22 n m P) hn (e22 n m hn prv P hP) t ht

theorem e24 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 24) t = true ↔ F24 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F24
  rw [tb_not n 3 m TT prv 24 23 (by decide) (by decide) rfl rfl t ht, bnot_iff, e23 n m hn prv P hP t ht]

theorem e25 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 25) t = true ↔ F25 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F25
  rw [tb_or n 3 m TT prv 25 1 24 (by decide) (by decide) rfl rfl t, Bool.or_eq_true, e1 n m hn prv P hP t ht, e24 n m hn prv P hP t ht]

theorem e26 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 26) t = true ↔ F26 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F26
  rw [tb_not n 3 m TT prv 26 1 (by decide) (by decide) rfl rfl t ht, bnot_iff, e1 n m hn prv P hP t ht]

theorem e27 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 27) t = true ↔ F27 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F27
  rw [tb_and n 3 m TT prv 27 25 26 (by decide) (by decide) rfl rfl t, Bool.and_eq_true, e25 n m hn prv P hP t ht, e26 n m hn prv P hP t ht]

theorem e28 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 28) t = true ↔ F28 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F28
  rw [tb_ex n 3 m TT prv 28 3 27 (by decide) (by decide) rfl rfl t ht]
  exact exr3 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 27) s) (F27 n m P) hn (e27 n m hn prv P hP) t ht

theorem e29 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 29) t = true ↔ F29 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F29
  rw [tb_ex n 3 m TT prv 29 2 28 (by decide) (by decide) rfl rfl t ht]
  exact exr2 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 28) s) (F28 n m P) hn (e28 n m hn prv P hP) t ht

theorem e30 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 30) t = true ↔ F30 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F30
  rw [tb_ex n 3 m TT prv 30 1 29 (by decide) (by decide) rfl rfl t ht]
  exact exr1 (fun s => Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 29) s) (F29 n m P) hn (e29 n m hn prv P hP) t ht

theorem e31 (n m : ℕ) (hn : 1 ≤ n) (prv : List ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hP : ∀ t, t < n ^ 3 → (Nat.testBit (getRel prv 25) t = true ↔ P (dig n t 1) (dig n t 2) (dig n t 3))) :
    ∀ t, t < n ^ 3 → (Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT prv) 31) t = true ↔ F31 n m P (dig n t 1) (dig n t 2) (dig n t 3)) := by
  intro t ht
  unfold F31
  rw [tb_not n 3 m TT prv 31 30 (by decide) (by decide) rfl rfl t ht, bnot_iff, e30 n m hn prv P hP t ht]

def Rk (n m : ℕ) : ℕ → ℕ → Prop
  | 0 => fun _ => False
  | k + 1 => fun x => F25 n m (fun a _ _ => Rk n m k a) x 0 0

def Three (n m : ℕ) (R : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ a b c, c < b ∧ b < a ∧ a < n ∧ adj m x a = true ∧ adj m x b = true ∧ adj m x c = true ∧
    ¬ R a ∧ ¬ R b ∧ ¬ R c

def Rem (n m x : ℕ) : Prop := ∀ S : ℕ → Bool,
    (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true → adj m v b = true →
      adj m v c = true → (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true

theorem Rk_succ (n m k x : ℕ) : Rk n m (k + 1) x ↔ (Rk n m k x ∨ ¬ Three n m (Rk n m k) x) := by
  show F25 n m (fun a _ _ => Rk n m k a) x 0 0 ↔ _
  unfold F25 F24 F23 F22 F21 F20 F19 F18 F17 F16 F15 F14 F13 F12 F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1 Three
  have hv : ∀ c, c < n → ((∃ v, v < n ∧ (Rk n m k v ∧ v = c)) ↔ Rk n m k c) := fun c hc =>
    ⟨fun ⟨_, _, h, hvc⟩ => hvc ▸ h, fun h => ⟨c, hc, h, rfl⟩⟩
  refine or_congr Iff.rfl (not_congr ?_)
  constructor
  · rintro ⟨a, ha, ⟨b, hb, ⟨c, hc, hnc, hxc, hcb⟩, hnb, hba, hxb⟩, hxa, hna⟩
    exact ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, fun h => hna ((hv a ha).2 h),
      fun h => hnb ((hv b hb).2 h), fun h => hnc ((hv c hc).2 h)⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc, hna, hnb, hnc⟩
    exact ⟨a, ha, ⟨b, by omega, ⟨c, by omega, fun h => hnc ((hv c (by omega)).1 h), hxc, hcb⟩,
      fun h => hnb ((hv b (by omega)).1 h), hba, hxb⟩, hxa, fun h => hna ((hv a ha).1 h)⟩

theorem hRk (n m : ℕ) (hn : 1 ≤ n) : ∀ k t, t < n ^ 3 →
    (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 25) t = true ↔ Rk n m k (dig n t 1)) := by
  intro k
  induction k with
  | zero =>
    intro t _
    simp only [iter]
    rw [getRel_zeros]
    simp [Rk]
  | succ k ih =>
    intro t ht
    rw [iter_succ']
    exact (e25 n m hn _ (fun a _ _ => Rk n m k a) ih t ht).trans Iff.rfl

theorem Rk_rem (n m : ℕ) (S : ℕ → Bool)
    (hS : ∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → adj m v a = true → adj m v b = true →
      adj m v c = true → (S a = true ∨ S b = true ∨ S c = true)) → S v = true) :
    ∀ k y, y < n → Rk n m k y → S y = true := by
  intro k
  induction k with
  | zero => intro y _ h; exact False.elim h
  | succ k ih =>
    intro y hy h
    rcases (Rk_succ n m k y).1 h with h1 | h1
    · exact ih y hy h1
    · apply hS y hy
      intro a b c hcb hba ha hya hyb hyc
      by_contra hcon
      simp only [not_or] at hcon
      exact h1 ⟨a, b, c, hcb, hba, ha, hya, hyb, hyc, fun h => hcon.1 (ih a ha h),
        fun h => hcon.2.1 (ih b (by omega) h), fun h => hcon.2.2 (ih c (by omega) h)⟩

theorem key (n m k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    getRel (iter n 3 m TT k (TT.map fun _ => 0)) 31 ≠ 0 → ∀ t, t < n ^ 3 →
      (Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 25) t = true ↔ Rem n m (dig n t 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  intro hne
  rw [iter_succ'] at hne
  have hb : ∀ i, getRel (PEqualNP.UniformTemplate.round n 3 m TT (iter n 3 m TT j (TT.map fun _ => 0))) i <
      2 ^ (n ^ 3) :=
    round_lt n 3 m TT _ (iter_lt n 3 m TT j _ (fun i => by rw [getRel_zeros]; exact Nat.two_pow_pos _))
  obtain ⟨i, hi⟩ : ∃ i, Nat.testBit (getRel (PEqualNP.UniformTemplate.round n 3 m TT
      (iter n 3 m TT j (TT.map fun _ => 0))) 31) i = true := by
    by_contra hc
    push_neg at hc
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    simpa using hc i
  have hi3 : i < n ^ 3 := by
    by_contra hc
    push_neg at hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hb 31) (Nat.pow_le_pow_right (by norm_num) hc))] at hi
    exact absurd hi (by decide)
  have hflag := (e31 n m hn _ (fun a _ _ => Rk n m j a) (hRk n m hn j) i hi3).1 hi
  unfold F31 F30 F29 F28 F27 F26 at hflag
  have hsub : ∀ a, a < n → Rk n m (j + 1) a → Rk n m j a := by
    intro a ha h
    by_contra hc
    exact hflag ⟨a, ha, 0, by omega, 0, by omega, h, hc⟩
  intro t ht
  rw [hRk n m hn (j + 1) t ht]
  have hx := dig_lt n t 1 hn
  generalize dig n t 1 = x at hx ⊢
  constructor
  · intro h S hS
    exact Rk_rem n m S hS (j + 1) x hx h
  · intro h
    classical
    have := h (fun y => decide (Rk n m (j + 1) y)) ?_
    · simpa using this
    · intro v _ hcl
      simp only [decide_eq_true_eq]
      rw [Rk_succ]
      right
      rintro ⟨a, b, c, hcb, hba, ha, hva, hvb, hvc, hna, hnb, hnc⟩
      rcases hcl a b c hcb hba ha hva hvb hvc with h1 | h1 | h1 <;>
        simp only [decide_eq_true_eq] at h1
      · exact hna (hsub a ha h1)
      · exact hnb (hsub b (by omega) h1)
      · exact hnc (hsub c (by omega) h1)

theorem main :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 25 26, PEqualNP.UniformTemplate.Rule.ex 3 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
      (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
        (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
    PEqualNP.UniformTemplate.getRel s 31 ≠ 0 →
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔ rem (PEqualNP.UniformTemplate.dig n t 1)) := by
  intro n m k hn hk
  dsimp only
  exact key n m k hn hk

end PEqualNP.Outside.L_lib_25077_aux

theorem PEqualNP.Outside.L_lib_25077 :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 25, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.and 1 5, PEqualNP.UniformTemplate.Rule.ex 1 6, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.and 9 14, PEqualNP.UniformTemplate.Rule.ex 2 15, PEqualNP.UniformTemplate.Rule.and 10 11, PEqualNP.UniformTemplate.Rule.and 12 17, PEqualNP.UniformTemplate.Rule.and 16 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 8 9, PEqualNP.UniformTemplate.Rule.and 20 21, PEqualNP.UniformTemplate.Rule.ex 2 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.or 1 24, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 25 26, PEqualNP.UniformTemplate.Rule.ex 3 27, PEqualNP.UniformTemplate.Rule.ex 2 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let rem : ℕ → Prop := fun x => ∀ S : ℕ → Bool,
      (∀ v : ℕ, v < n → (∀ a b c : ℕ, c < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v c = true →
        (S a = true ∨ S b = true ∨ S c = true)) → S v = true) → S x = true
    PEqualNP.UniformTemplate.getRel s 31 ≠ 0 →
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔ rem (PEqualNP.UniformTemplate.dig n t 1)) := by
  exact PEqualNP.Outside.L_lib_25077_aux.main
