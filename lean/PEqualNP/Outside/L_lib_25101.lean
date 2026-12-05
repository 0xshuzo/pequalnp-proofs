import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25101_aux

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

theorem block_bit (n r m : ℕ) (rules : List Rule) (h : NoPrev rules) (k : ℕ) (hk : 1 ≤ k) (s0 : List ℕ)
    (i t : ℕ) (ht : t < n ^ r) :
    Nat.testBit (getRel (iter n r m rules k s0) i) t = gp (semRound n r m rules) i t := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_eq n r m rules h, getRel_map, testBit_maskOf]
  simp [ht]

theorem four_dig (n t a b c d : ℕ) (hn : 1 ≤ n) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    dig n (setDig n (setDig n (setDig n (setDig n t 1 a) 2 b) 3 c) 4 d) 1 = a ∧
    dig n (setDig n (setDig n (setDig n (setDig n t 1 a) 2 b) 3 c) 4 d) 2 = b ∧
    dig n (setDig n (setDig n (setDig n (setDig n t 1 a) 2 b) 3 c) 4 d) 3 = c ∧
    dig n (setDig n (setDig n (setDig n (setDig n t 1 a) 2 b) 3 c) 4 d) 4 = d := by
  refine ⟨?_, ?_, ?_, dig_setDig_self _ _ _ _ hn hd⟩
  · rw [dig_setDig_ne _ _ 4 1 _ hn (by norm_num) (by norm_num) (by norm_num) hd,
      dig_setDig_ne _ _ 3 1 _ hn (by norm_num) (by norm_num) (by norm_num) hc,
      dig_setDig_ne _ _ 2 1 _ hn (by norm_num) (by norm_num) (by norm_num) hb, dig_setDig_self _ _ _ _ hn ha]
  · rw [dig_setDig_ne _ _ 4 2 _ hn (by norm_num) (by norm_num) (by norm_num) hd,
      dig_setDig_ne _ _ 3 2 _ hn (by norm_num) (by norm_num) (by norm_num) hc, dig_setDig_self _ _ _ _ hn hb]
  · rw [dig_setDig_ne _ _ 4 3 _ hn (by norm_num) (by norm_num) (by norm_num) hd, dig_setDig_self _ _ _ _ hn hc]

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

theorem bnot_iff (x : Bool) : ((!x) = true) ↔ ¬ (x = true) := by cases x <;> simp

theorem exs1 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    ((List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && f (setDig n t 1 v)) = true ↔
      ∃ v, v < n ∧ P v (dig n t 2) (dig n t 3) := by
  rw [any_ex3 n t 1 f hn le_rfl (by norm_num) ht]
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 1 v 3 hn le_rfl (by norm_num) hv ht), g11 n t v hn hv, g12 n t v hn hv, g13 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 1 v 3 hn le_rfl (by norm_num) hv ht), g11 n t v hn hv, g12 n t v hn hv, g13 n t v hn hv]
    exact h

theorem exs2 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    ((List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && f (setDig n t 2 v)) = true ↔
      ∃ v, v < n ∧ P (dig n t 1) v (dig n t 3) := by
  rw [any_ex3 n t 2 f hn (by norm_num) (by norm_num) ht]
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 2 v 3 hn (by norm_num) (by norm_num) hv ht), g21 n t v hn hv, g22 n t v hn hv, g23 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 2 v 3 hn (by norm_num) (by norm_num) hv ht), g21 n t v hn hv, g22 n t v hn hv, g23 n t v hn hv]
    exact h

theorem exs3 (f : ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ s, s < n ^ 3 → (f s = true ↔ P (dig n s 1) (dig n s 2) (dig n s 3))) (t : ℕ) (ht : t < n ^ 3) :
    ((List.range n).any fun v => decide (setDig n t 3 v < n ^ 3) && f (setDig n t 3 v)) = true ↔
      ∃ v, v < n ∧ P (dig n t 1) (dig n t 2) v := by
  rw [any_ex3 n t 3 f hn (by norm_num) le_rfl ht]
  apply exists_congr; intro v
  constructor
  · rintro ⟨hv, h⟩
    rw [hf _ (setDig_lt n t 3 v 3 hn (by norm_num) le_rfl hv ht), g31 n t v hn hv, g32 n t v hn hv, g33 n t v hn hv] at h
    exact ⟨hv, h⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    rw [hf _ (setDig_lt n t 3 v 3 hn (by norm_num) le_rfl hv ht), g31 n t v hn hv, g32 n t v hn hv, g33 n t v hn hv]
    exact h

def Q1 (n m t : ℕ) : Bool := dig n t 1 == dig n t 2
def F1 (n m x1 x2 x3 : ℕ) : Prop := x1 = x2
def Q2 (n m t : ℕ) : Bool := !Q1 n m t
def F2 (n m x1 x2 x3 : ℕ) : Prop := ¬ F1 n m x1 x2 x3
def Q3 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 2)
def F3 (n m x1 x2 x3 : ℕ) : Prop := adj m x1 x2 = true
def Q4 (n m t : ℕ) : Bool := !Q3 n m t
def F4 (n m x1 x2 x3 : ℕ) : Prop := ¬ F3 n m x1 x2 x3
def Q5 (n m t : ℕ) : Bool := Q2 n m t && Q4 n m t
def F5 (n m x1 x2 x3 : ℕ) : Prop := F2 n m x1 x2 x3 ∧ F4 n m x1 x2 x3
def Q6 (n m t : ℕ) : Bool := dig n t 1 == dig n t 3
def F6 (n m x1 x2 x3 : ℕ) : Prop := x1 = x3
def Q7 (n m t : ℕ) : Bool := !Q6 n m t
def F7 (n m x1 x2 x3 : ℕ) : Prop := ¬ F6 n m x1 x2 x3
def Q8 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 3)
def F8 (n m x1 x2 x3 : ℕ) : Prop := adj m x1 x3 = true
def Q9 (n m t : ℕ) : Bool := !Q8 n m t
def F9 (n m x1 x2 x3 : ℕ) : Prop := ¬ F8 n m x1 x2 x3
def Q10 (n m t : ℕ) : Bool := Q7 n m t && Q9 n m t
def F10 (n m x1 x2 x3 : ℕ) : Prop := F7 n m x1 x2 x3 ∧ F9 n m x1 x2 x3
def Q11 (n m t : ℕ) : Bool := adj m (dig n t 2) (dig n t 3)
def F11 (n m x1 x2 x3 : ℕ) : Prop := adj m x2 x3 = true
def Q12 (n m t : ℕ) : Bool := Q5 n m t && Q10 n m t
def F12 (n m x1 x2 x3 : ℕ) : Prop := F5 n m x1 x2 x3 ∧ F10 n m x1 x2 x3
def Q13 (n m t : ℕ) : Bool := Q11 n m t && Q12 n m t
def F13 (n m x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F12 n m x1 x2 x3
def Q14 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 3 v < n ^ 3) && Q13 n m (setDig n t 3 v)
def F14 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F13 n m x1 x2 v
def Q15 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q14 n m (setDig n t 2 v)
def F15 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F14 n m x1 v x3
def Q16 (n m t : ℕ) : Bool := !Q15 n m t
def F16 (n m x1 x2 x3 : ℕ) : Prop := ¬ F15 n m x1 x2 x3
def Q17 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q16 n m (setDig n t 1 v)
def F17 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F16 n m v x2 x3

abbrev TT : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.ex 1 16]

theorem sem_Q1 (n m t : ℕ) : gp (semRound n 3 m TT) 1 t = Q1 n m t := by
  rw [gp_step n 3 m TT 1 (by decide) (by decide) (Rule.eq 1 2) rfl rfl]
  simp only [semRule, Q1]

theorem sem_Q2 (n m t : ℕ) : gp (semRound n 3 m TT) 2 t = Q2 n m t := by
  rw [gp_step n 3 m TT 2 (by decide) (by decide) (Rule.not 1) rfl rfl]
  simp only [semRule, Q2, sem_Q1]

theorem sem_Q3 (n m t : ℕ) : gp (semRound n 3 m TT) 3 t = Q3 n m t := by
  rw [gp_step n 3 m TT 3 (by decide) (by decide) (Rule.E 1 2) rfl rfl]
  simp only [semRule, Q3]

theorem sem_Q4 (n m t : ℕ) : gp (semRound n 3 m TT) 4 t = Q4 n m t := by
  rw [gp_step n 3 m TT 4 (by decide) (by decide) (Rule.not 3) rfl rfl]
  simp only [semRule, Q4, sem_Q3]

theorem sem_Q5 (n m t : ℕ) : gp (semRound n 3 m TT) 5 t = Q5 n m t := by
  rw [gp_step n 3 m TT 5 (by decide) (by decide) (Rule.and 2 4) rfl rfl]
  simp only [semRule, Q5, sem_Q2, sem_Q4]

theorem sem_Q6 (n m t : ℕ) : gp (semRound n 3 m TT) 6 t = Q6 n m t := by
  rw [gp_step n 3 m TT 6 (by decide) (by decide) (Rule.eq 1 3) rfl rfl]
  simp only [semRule, Q6]

theorem sem_Q7 (n m t : ℕ) : gp (semRound n 3 m TT) 7 t = Q7 n m t := by
  rw [gp_step n 3 m TT 7 (by decide) (by decide) (Rule.not 6) rfl rfl]
  simp only [semRule, Q7, sem_Q6]

theorem sem_Q8 (n m t : ℕ) : gp (semRound n 3 m TT) 8 t = Q8 n m t := by
  rw [gp_step n 3 m TT 8 (by decide) (by decide) (Rule.E 1 3) rfl rfl]
  simp only [semRule, Q8]

theorem sem_Q9 (n m t : ℕ) : gp (semRound n 3 m TT) 9 t = Q9 n m t := by
  rw [gp_step n 3 m TT 9 (by decide) (by decide) (Rule.not 8) rfl rfl]
  simp only [semRule, Q9, sem_Q8]

theorem sem_Q10 (n m t : ℕ) : gp (semRound n 3 m TT) 10 t = Q10 n m t := by
  rw [gp_step n 3 m TT 10 (by decide) (by decide) (Rule.and 7 9) rfl rfl]
  simp only [semRule, Q10, sem_Q7, sem_Q9]

theorem sem_Q11 (n m t : ℕ) : gp (semRound n 3 m TT) 11 t = Q11 n m t := by
  rw [gp_step n 3 m TT 11 (by decide) (by decide) (Rule.E 2 3) rfl rfl]
  simp only [semRule, Q11]

theorem sem_Q12 (n m t : ℕ) : gp (semRound n 3 m TT) 12 t = Q12 n m t := by
  rw [gp_step n 3 m TT 12 (by decide) (by decide) (Rule.and 5 10) rfl rfl]
  simp only [semRule, Q12, sem_Q5, sem_Q10]

theorem sem_Q13 (n m t : ℕ) : gp (semRound n 3 m TT) 13 t = Q13 n m t := by
  rw [gp_step n 3 m TT 13 (by decide) (by decide) (Rule.and 11 12) rfl rfl]
  simp only [semRule, Q13, sem_Q11, sem_Q12]

theorem sem_Q14 (n m t : ℕ) : gp (semRound n 3 m TT) 14 t = Q14 n m t := by
  rw [gp_step n 3 m TT 14 (by decide) (by decide) (Rule.ex 3 13) rfl rfl]
  simp only [semRule, Q14, sem_Q13]

theorem sem_Q15 (n m t : ℕ) : gp (semRound n 3 m TT) 15 t = Q15 n m t := by
  rw [gp_step n 3 m TT 15 (by decide) (by decide) (Rule.ex 2 14) rfl rfl]
  simp only [semRule, Q15, sem_Q14]

theorem sem_Q16 (n m t : ℕ) : gp (semRound n 3 m TT) 16 t = Q16 n m t := by
  rw [gp_step n 3 m TT 16 (by decide) (by decide) (Rule.not 15) rfl rfl]
  simp only [semRule, Q16, sem_Q15]

theorem sem_Q17 (n m t : ℕ) : gp (semRound n 3 m TT) 17 t = Q17 n m t := by
  rw [gp_step n 3 m TT 17 (by decide) (by decide) (Rule.ex 1 16) rfl rfl]
  simp only [semRule, Q17, sem_Q16]

theorem e1 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q1 n m t = true ↔ F1 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q1, F1, beq_iff_eq]

theorem e2 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q2 n m t = true ↔ F2 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q2 F2; rw [bnot_iff, e1 n m hn t ht]

theorem e3 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q3 n m t = true ↔ F3 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q3, F3]

theorem e4 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q4 n m t = true ↔ F4 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q4 F4; rw [bnot_iff, e3 n m hn t ht]

theorem e5 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q5 n m t = true ↔ F5 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q5 F5; rw [Bool.and_eq_true, e2 n m hn t ht, e4 n m hn t ht]

theorem e6 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q6 n m t = true ↔ F6 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q6, F6, beq_iff_eq]

theorem e7 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q7 n m t = true ↔ F7 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q7 F7; rw [bnot_iff, e6 n m hn t ht]

theorem e8 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q8 n m t = true ↔ F8 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q8, F8]

theorem e9 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q9 n m t = true ↔ F9 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q9 F9; rw [bnot_iff, e8 n m hn t ht]

theorem e10 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q10 n m t = true ↔ F10 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q10 F10; rw [Bool.and_eq_true, e7 n m hn t ht, e9 n m hn t ht]

theorem e11 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q11 n m t = true ↔ F11 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q11, F11]

theorem e12 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q12 n m t = true ↔ F12 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q12 F12; rw [Bool.and_eq_true, e5 n m hn t ht, e10 n m hn t ht]

theorem e13 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q13 n m t = true ↔ F13 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q13 F13; rw [Bool.and_eq_true, e11 n m hn t ht, e12 n m hn t ht]

theorem e14 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q14 n m t = true ↔ F14 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs3 (Q13 n m) (F13 n m) hn (e13 n m hn) t ht

theorem e15 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q15 n m t = true ↔ F15 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q14 n m) (F14 n m) hn (e14 n m hn) t ht

theorem e16 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q16 n m t = true ↔ F16 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q16 F16; rw [bnot_iff, e15 n m hn t ht]

theorem e17 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q17 n m t = true ↔ F17 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q16 n m) (F16 n m) hn (e16 n m hn) t ht

theorem ans_iff (n m : ℕ) (hn : 1 ≤ n) (F : Prop)
    (hF : ∀ t, t < n ^ 3 → (gp (semRound n 3 m TT) TT.length t = true ↔ F)) :
    answer n 3 m TT = true ↔ F := by
  rw [answer_iff n 3 m TT hn (by decide) (by intro i hi; simp at hi)]
  have hn3 : 0 < n ^ 3 := pow_pos (by omega) 3
  constructor
  · intro h; exact (hF 0 hn3).1 (h 0 hn3)
  · intro h t ht; exact (hF t ht).2 h

theorem main :
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16]
    PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      (∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
        PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false → PEqualNP.UniformTemplate.adj m u v = false)) := by
  intro n m hn
  dsimp only
  refine ⟨by decide, ?_⟩
  have hl : TT.length = 17 := rfl
  refine (ans_iff n m hn (∃ a, a < n ∧ ¬ ∃ b, b < n ∧ ∃ c, c < n ∧ F13 n m a b c)
    (fun t ht => ?_)).trans ?_
  · rw [hl, sem_Q17, e17 n m hn t ht]
    exact Iff.rfl
  · unfold F13 F12 F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨a, ha, fun u v hu hv hua hva hau hav => ?_⟩
      by_contra huv
      exact h ⟨u, hu, v, hv, by simpa using huv, ⟨⟨fun e => hua e.symm, by simp [hau]⟩,
        ⟨fun e => hva e.symm, by simp [hav]⟩⟩⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨a, ha, ?_⟩
      rintro ⟨u, hu, v, hv, huv, ⟨hau, hnau⟩, ⟨hav, hnav⟩⟩
      have := h u v hu hv (fun e => hau e.symm) (fun e => hav e.symm) (by simpa using hnau)
        (by simpa using hnav)
      rw [this] at huv
      exact absurd huv (by decide)

end PEqualNP.Outside.L_lib_25101_aux

theorem PEqualNP.Outside.L_lib_25101 :
  ∀ n m : ℕ, 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16]
    PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
    (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
      (∃ a : ℕ, a < n ∧ ∀ u v : ℕ, u < n → v < n → u ≠ a → v ≠ a →
        PEqualNP.UniformTemplate.adj m a u = false → PEqualNP.UniformTemplate.adj m a v = false → PEqualNP.UniformTemplate.adj m u v = false)) := by
  exact PEqualNP.Outside.L_lib_25101_aux.main
