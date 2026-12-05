import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25059_aux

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

def Q1 (n m t : ℕ) : Bool := decide (dig n t 1 < dig n t 3)
def F1 (n m x1 x2 x3 : ℕ) : Prop := x1 < x3
def Q2 (n m t : ℕ) : Bool := adj m (dig n t 2) (dig n t 1)
def F2 (n m x1 x2 x3 : ℕ) : Prop := adj m x2 x1 = true
def Q3 (n m t : ℕ) : Bool := Q1 n m t && Q2 n m t
def F3 (n m x1 x2 x3 : ℕ) : Prop := F1 n m x1 x2 x3 ∧ F2 n m x1 x2 x3
def Q4 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q3 n m (setDig n t 1 v)
def F4 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F3 n m v x2 x3
def Q5 (n m t : ℕ) : Bool := decide (dig n t 3 < dig n t 1)
def F5 (n m x1 x2 x3 : ℕ) : Prop := x3 < x1
def Q6 (n m t : ℕ) : Bool := adj m (dig n t 2) (dig n t 3)
def F6 (n m x1 x2 x3 : ℕ) : Prop := adj m x2 x3 = true
def Q7 (n m t : ℕ) : Bool := Q5 n m t && Q6 n m t
def F7 (n m x1 x2 x3 : ℕ) : Prop := F5 n m x1 x2 x3 ∧ F6 n m x1 x2 x3
def Q8 (n m t : ℕ) : Bool := Q4 n m t && Q7 n m t
def F8 (n m x1 x2 x3 : ℕ) : Prop := F4 n m x1 x2 x3 ∧ F7 n m x1 x2 x3
def Q9 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 3 v < n ^ 3) && Q8 n m (setDig n t 3 v)
def F9 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F8 n m x1 x2 v
def Q10 (n m t : ℕ) : Bool := Q2 n m t && Q9 n m t
def F10 (n m x1 x2 x3 : ℕ) : Prop := F2 n m x1 x2 x3 ∧ F9 n m x1 x2 x3
def Q11 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q10 n m (setDig n t 1 v)
def F11 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F10 n m v x2 x3
def Q12 (n m t : ℕ) : Bool := decide (dig n t 2 < dig n t 3)
def F12 (n m x1 x2 x3 : ℕ) : Prop := x2 < x3
def Q13 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 2)
def F13 (n m x1 x2 x3 : ℕ) : Prop := adj m x1 x2 = true
def Q14 (n m t : ℕ) : Bool := Q12 n m t && Q13 n m t
def F14 (n m x1 x2 x3 : ℕ) : Prop := F12 n m x1 x2 x3 ∧ F13 n m x1 x2 x3
def Q15 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q14 n m (setDig n t 2 v)
def F15 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F14 n m x1 v x3
def Q16 (n m t : ℕ) : Bool := decide (dig n t 3 < dig n t 2)
def F16 (n m x1 x2 x3 : ℕ) : Prop := x3 < x2
def Q17 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 3)
def F17 (n m x1 x2 x3 : ℕ) : Prop := adj m x1 x3 = true
def Q18 (n m t : ℕ) : Bool := Q16 n m t && Q17 n m t
def F18 (n m x1 x2 x3 : ℕ) : Prop := F16 n m x1 x2 x3 ∧ F17 n m x1 x2 x3
def Q19 (n m t : ℕ) : Bool := Q15 n m t && Q18 n m t
def F19 (n m x1 x2 x3 : ℕ) : Prop := F15 n m x1 x2 x3 ∧ F18 n m x1 x2 x3
def Q20 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 3 v < n ^ 3) && Q19 n m (setDig n t 3 v)
def F20 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F19 n m x1 x2 v
def Q21 (n m t : ℕ) : Bool := Q13 n m t && Q20 n m t
def F21 (n m x1 x2 x3 : ℕ) : Prop := F13 n m x1 x2 x3 ∧ F20 n m x1 x2 x3
def Q22 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q21 n m (setDig n t 2 v)
def F22 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F21 n m x1 v x3
def Q23 (n m t : ℕ) : Bool := decide (dig n t 2 < dig n t 1)
def F23 (n m x1 x2 x3 : ℕ) : Prop := x2 < x1
def Q24 (n m t : ℕ) : Bool := Q11 n m t && Q23 n m t
def F24 (n m x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F23 n m x1 x2 x3
def Q25 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q24 n m (setDig n t 2 v)
def F25 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F24 n m x1 v x3
def Q26 (n m t : ℕ) : Bool := Q22 n m t && Q25 n m t
def F26 (n m x1 x2 x3 : ℕ) : Prop := F22 n m x1 x2 x3 ∧ F25 n m x1 x2 x3
def Q27 (n m t : ℕ) : Bool := decide (dig n t 1 < dig n t 2)
def F27 (n m x1 x2 x3 : ℕ) : Prop := x1 < x2
def Q28 (n m t : ℕ) : Bool := Q26 n m t && Q27 n m t
def F28 (n m x1 x2 x3 : ℕ) : Prop := F26 n m x1 x2 x3 ∧ F27 n m x1 x2 x3
def Q29 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q28 n m (setDig n t 1 v)
def F29 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F28 n m v x2 x3
def Q30 (n m t : ℕ) : Bool := Q11 n m t && Q29 n m t
def F30 (n m x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F29 n m x1 x2 x3
def Q31 (n m t : ℕ) : Bool := Q23 n m t && Q30 n m t
def F31 (n m x1 x2 x3 : ℕ) : Prop := F23 n m x1 x2 x3 ∧ F30 n m x1 x2 x3
def Q32 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q31 n m (setDig n t 2 v)
def F32 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F31 n m x1 v x3
def Q33 (n m t : ℕ) : Bool := Q22 n m t && Q32 n m t
def F33 (n m x1 x2 x3 : ℕ) : Prop := F22 n m x1 x2 x3 ∧ F32 n m x1 x2 x3

abbrev TT : List Rule := [Rule.lt 1 3, Rule.E 2 1, Rule.and 1 2, Rule.ex 1 3, Rule.lt 3 1, Rule.E 2 3, Rule.and 5 6, Rule.and 4 7, Rule.ex 3 8, Rule.and 2 9, Rule.ex 1 10, Rule.lt 2 3, Rule.E 1 2, Rule.and 12 13, Rule.ex 2 14, Rule.lt 3 2, Rule.E 1 3, Rule.and 16 17, Rule.and 15 18, Rule.ex 3 19, Rule.and 13 20, Rule.ex 2 21, Rule.lt 2 1, Rule.and 11 23, Rule.ex 2 24, Rule.and 22 25, Rule.lt 1 2, Rule.and 26 27, Rule.ex 1 28, Rule.and 11 29, Rule.and 23 30, Rule.ex 2 31, Rule.and 22 32, Rule.ex 1 33, Rule.not 34]

theorem sem_Q1 (n m t : ℕ) : gp (semRound n 3 m TT) 1 t = Q1 n m t := by
  rw [gp_step n 3 m TT 1 (by decide) (by decide) (Rule.lt 1 3) rfl rfl]
  simp only [semRule, Q1]

theorem sem_Q2 (n m t : ℕ) : gp (semRound n 3 m TT) 2 t = Q2 n m t := by
  rw [gp_step n 3 m TT 2 (by decide) (by decide) (Rule.E 2 1) rfl rfl]
  simp only [semRule, Q2]

theorem sem_Q3 (n m t : ℕ) : gp (semRound n 3 m TT) 3 t = Q3 n m t := by
  rw [gp_step n 3 m TT 3 (by decide) (by decide) (Rule.and 1 2) rfl rfl]
  simp only [semRule, Q3, sem_Q1, sem_Q2]

theorem sem_Q4 (n m t : ℕ) : gp (semRound n 3 m TT) 4 t = Q4 n m t := by
  rw [gp_step n 3 m TT 4 (by decide) (by decide) (Rule.ex 1 3) rfl rfl]
  simp only [semRule, Q4, sem_Q3]

theorem sem_Q5 (n m t : ℕ) : gp (semRound n 3 m TT) 5 t = Q5 n m t := by
  rw [gp_step n 3 m TT 5 (by decide) (by decide) (Rule.lt 3 1) rfl rfl]
  simp only [semRule, Q5]

theorem sem_Q6 (n m t : ℕ) : gp (semRound n 3 m TT) 6 t = Q6 n m t := by
  rw [gp_step n 3 m TT 6 (by decide) (by decide) (Rule.E 2 3) rfl rfl]
  simp only [semRule, Q6]

theorem sem_Q7 (n m t : ℕ) : gp (semRound n 3 m TT) 7 t = Q7 n m t := by
  rw [gp_step n 3 m TT 7 (by decide) (by decide) (Rule.and 5 6) rfl rfl]
  simp only [semRule, Q7, sem_Q5, sem_Q6]

theorem sem_Q8 (n m t : ℕ) : gp (semRound n 3 m TT) 8 t = Q8 n m t := by
  rw [gp_step n 3 m TT 8 (by decide) (by decide) (Rule.and 4 7) rfl rfl]
  simp only [semRule, Q8, sem_Q4, sem_Q7]

theorem sem_Q9 (n m t : ℕ) : gp (semRound n 3 m TT) 9 t = Q9 n m t := by
  rw [gp_step n 3 m TT 9 (by decide) (by decide) (Rule.ex 3 8) rfl rfl]
  simp only [semRule, Q9, sem_Q8]

theorem sem_Q10 (n m t : ℕ) : gp (semRound n 3 m TT) 10 t = Q10 n m t := by
  rw [gp_step n 3 m TT 10 (by decide) (by decide) (Rule.and 2 9) rfl rfl]
  simp only [semRule, Q10, sem_Q2, sem_Q9]

theorem sem_Q11 (n m t : ℕ) : gp (semRound n 3 m TT) 11 t = Q11 n m t := by
  rw [gp_step n 3 m TT 11 (by decide) (by decide) (Rule.ex 1 10) rfl rfl]
  simp only [semRule, Q11, sem_Q10]

theorem sem_Q12 (n m t : ℕ) : gp (semRound n 3 m TT) 12 t = Q12 n m t := by
  rw [gp_step n 3 m TT 12 (by decide) (by decide) (Rule.lt 2 3) rfl rfl]
  simp only [semRule, Q12]

theorem sem_Q13 (n m t : ℕ) : gp (semRound n 3 m TT) 13 t = Q13 n m t := by
  rw [gp_step n 3 m TT 13 (by decide) (by decide) (Rule.E 1 2) rfl rfl]
  simp only [semRule, Q13]

theorem sem_Q14 (n m t : ℕ) : gp (semRound n 3 m TT) 14 t = Q14 n m t := by
  rw [gp_step n 3 m TT 14 (by decide) (by decide) (Rule.and 12 13) rfl rfl]
  simp only [semRule, Q14, sem_Q12, sem_Q13]

theorem sem_Q15 (n m t : ℕ) : gp (semRound n 3 m TT) 15 t = Q15 n m t := by
  rw [gp_step n 3 m TT 15 (by decide) (by decide) (Rule.ex 2 14) rfl rfl]
  simp only [semRule, Q15, sem_Q14]

theorem sem_Q16 (n m t : ℕ) : gp (semRound n 3 m TT) 16 t = Q16 n m t := by
  rw [gp_step n 3 m TT 16 (by decide) (by decide) (Rule.lt 3 2) rfl rfl]
  simp only [semRule, Q16]

theorem sem_Q17 (n m t : ℕ) : gp (semRound n 3 m TT) 17 t = Q17 n m t := by
  rw [gp_step n 3 m TT 17 (by decide) (by decide) (Rule.E 1 3) rfl rfl]
  simp only [semRule, Q17]

theorem sem_Q18 (n m t : ℕ) : gp (semRound n 3 m TT) 18 t = Q18 n m t := by
  rw [gp_step n 3 m TT 18 (by decide) (by decide) (Rule.and 16 17) rfl rfl]
  simp only [semRule, Q18, sem_Q16, sem_Q17]

theorem sem_Q19 (n m t : ℕ) : gp (semRound n 3 m TT) 19 t = Q19 n m t := by
  rw [gp_step n 3 m TT 19 (by decide) (by decide) (Rule.and 15 18) rfl rfl]
  simp only [semRule, Q19, sem_Q15, sem_Q18]

theorem sem_Q20 (n m t : ℕ) : gp (semRound n 3 m TT) 20 t = Q20 n m t := by
  rw [gp_step n 3 m TT 20 (by decide) (by decide) (Rule.ex 3 19) rfl rfl]
  simp only [semRule, Q20, sem_Q19]

theorem sem_Q21 (n m t : ℕ) : gp (semRound n 3 m TT) 21 t = Q21 n m t := by
  rw [gp_step n 3 m TT 21 (by decide) (by decide) (Rule.and 13 20) rfl rfl]
  simp only [semRule, Q21, sem_Q13, sem_Q20]

theorem sem_Q22 (n m t : ℕ) : gp (semRound n 3 m TT) 22 t = Q22 n m t := by
  rw [gp_step n 3 m TT 22 (by decide) (by decide) (Rule.ex 2 21) rfl rfl]
  simp only [semRule, Q22, sem_Q21]

theorem sem_Q23 (n m t : ℕ) : gp (semRound n 3 m TT) 23 t = Q23 n m t := by
  rw [gp_step n 3 m TT 23 (by decide) (by decide) (Rule.lt 2 1) rfl rfl]
  simp only [semRule, Q23]

theorem sem_Q24 (n m t : ℕ) : gp (semRound n 3 m TT) 24 t = Q24 n m t := by
  rw [gp_step n 3 m TT 24 (by decide) (by decide) (Rule.and 11 23) rfl rfl]
  simp only [semRule, Q24, sem_Q11, sem_Q23]

theorem sem_Q25 (n m t : ℕ) : gp (semRound n 3 m TT) 25 t = Q25 n m t := by
  rw [gp_step n 3 m TT 25 (by decide) (by decide) (Rule.ex 2 24) rfl rfl]
  simp only [semRule, Q25, sem_Q24]

theorem sem_Q26 (n m t : ℕ) : gp (semRound n 3 m TT) 26 t = Q26 n m t := by
  rw [gp_step n 3 m TT 26 (by decide) (by decide) (Rule.and 22 25) rfl rfl]
  simp only [semRule, Q26, sem_Q22, sem_Q25]

theorem sem_Q27 (n m t : ℕ) : gp (semRound n 3 m TT) 27 t = Q27 n m t := by
  rw [gp_step n 3 m TT 27 (by decide) (by decide) (Rule.lt 1 2) rfl rfl]
  simp only [semRule, Q27]

theorem sem_Q28 (n m t : ℕ) : gp (semRound n 3 m TT) 28 t = Q28 n m t := by
  rw [gp_step n 3 m TT 28 (by decide) (by decide) (Rule.and 26 27) rfl rfl]
  simp only [semRule, Q28, sem_Q26, sem_Q27]

theorem sem_Q29 (n m t : ℕ) : gp (semRound n 3 m TT) 29 t = Q29 n m t := by
  rw [gp_step n 3 m TT 29 (by decide) (by decide) (Rule.ex 1 28) rfl rfl]
  simp only [semRule, Q29, sem_Q28]

theorem sem_Q30 (n m t : ℕ) : gp (semRound n 3 m TT) 30 t = Q30 n m t := by
  rw [gp_step n 3 m TT 30 (by decide) (by decide) (Rule.and 11 29) rfl rfl]
  simp only [semRule, Q30, sem_Q11, sem_Q29]

theorem sem_Q31 (n m t : ℕ) : gp (semRound n 3 m TT) 31 t = Q31 n m t := by
  rw [gp_step n 3 m TT 31 (by decide) (by decide) (Rule.and 23 30) rfl rfl]
  simp only [semRule, Q31, sem_Q23, sem_Q30]

theorem sem_Q32 (n m t : ℕ) : gp (semRound n 3 m TT) 32 t = Q32 n m t := by
  rw [gp_step n 3 m TT 32 (by decide) (by decide) (Rule.ex 2 31) rfl rfl]
  simp only [semRule, Q32, sem_Q31]

theorem sem_Q33 (n m t : ℕ) : gp (semRound n 3 m TT) 33 t = Q33 n m t := by
  rw [gp_step n 3 m TT 33 (by decide) (by decide) (Rule.and 22 32) rfl rfl]
  simp only [semRule, Q33, sem_Q22, sem_Q32]

theorem e1 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q1 n m t = true ↔ F1 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q1, F1, decide_eq_true_eq]

theorem e2 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q2 n m t = true ↔ F2 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q2, F2]

theorem e3 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q3 n m t = true ↔ F3 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q3 F3; rw [Bool.and_eq_true, e1 n m hn t ht, e2 n m hn t ht]

theorem e4 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q4 n m t = true ↔ F4 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q3 n m) (F3 n m) hn (e3 n m hn) t ht

theorem e5 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q5 n m t = true ↔ F5 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q5, F5, decide_eq_true_eq]

theorem e6 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q6 n m t = true ↔ F6 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q6, F6]

theorem e7 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q7 n m t = true ↔ F7 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q7 F7; rw [Bool.and_eq_true, e5 n m hn t ht, e6 n m hn t ht]

theorem e8 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q8 n m t = true ↔ F8 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q8 F8; rw [Bool.and_eq_true, e4 n m hn t ht, e7 n m hn t ht]

theorem e9 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q9 n m t = true ↔ F9 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs3 (Q8 n m) (F8 n m) hn (e8 n m hn) t ht

theorem e10 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q10 n m t = true ↔ F10 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q10 F10; rw [Bool.and_eq_true, e2 n m hn t ht, e9 n m hn t ht]

theorem e11 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q11 n m t = true ↔ F11 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q10 n m) (F10 n m) hn (e10 n m hn) t ht

theorem e12 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q12 n m t = true ↔ F12 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q12, F12, decide_eq_true_eq]

theorem e13 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q13 n m t = true ↔ F13 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q13, F13]

theorem e14 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q14 n m t = true ↔ F14 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q14 F14; rw [Bool.and_eq_true, e12 n m hn t ht, e13 n m hn t ht]

theorem e15 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q15 n m t = true ↔ F15 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q14 n m) (F14 n m) hn (e14 n m hn) t ht

theorem e16 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q16 n m t = true ↔ F16 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q16, F16, decide_eq_true_eq]

theorem e17 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q17 n m t = true ↔ F17 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q17, F17]

theorem e18 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q18 n m t = true ↔ F18 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q18 F18; rw [Bool.and_eq_true, e16 n m hn t ht, e17 n m hn t ht]

theorem e19 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q19 n m t = true ↔ F19 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q19 F19; rw [Bool.and_eq_true, e15 n m hn t ht, e18 n m hn t ht]

theorem e20 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q20 n m t = true ↔ F20 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs3 (Q19 n m) (F19 n m) hn (e19 n m hn) t ht

theorem e21 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q21 n m t = true ↔ F21 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q21 F21; rw [Bool.and_eq_true, e13 n m hn t ht, e20 n m hn t ht]

theorem e22 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q22 n m t = true ↔ F22 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q21 n m) (F21 n m) hn (e21 n m hn) t ht

theorem e23 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q23 n m t = true ↔ F23 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q23, F23, decide_eq_true_eq]

theorem e24 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q24 n m t = true ↔ F24 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q24 F24; rw [Bool.and_eq_true, e11 n m hn t ht, e23 n m hn t ht]

theorem e25 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q25 n m t = true ↔ F25 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q24 n m) (F24 n m) hn (e24 n m hn) t ht

theorem e26 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q26 n m t = true ↔ F26 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q26 F26; rw [Bool.and_eq_true, e22 n m hn t ht, e25 n m hn t ht]

theorem e27 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q27 n m t = true ↔ F27 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q27, F27, decide_eq_true_eq]

theorem e28 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q28 n m t = true ↔ F28 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q28 F28; rw [Bool.and_eq_true, e26 n m hn t ht, e27 n m hn t ht]

theorem e29 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q29 n m t = true ↔ F29 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q28 n m) (F28 n m) hn (e28 n m hn) t ht

theorem e30 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q30 n m t = true ↔ F30 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q30 F30; rw [Bool.and_eq_true, e11 n m hn t ht, e29 n m hn t ht]

theorem e31 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q31 n m t = true ↔ F31 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q31 F31; rw [Bool.and_eq_true, e23 n m hn t ht, e30 n m hn t ht]

theorem e32 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q32 n m t = true ↔ F32 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q31 n m) (F31 n m) hn (e31 n m hn) t ht

theorem e33 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q33 n m t = true ↔ F33 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q33 F33; rw [Bool.and_eq_true, e22 n m hn t ht, e32 n m hn t ht]

def Big (n m x : ℕ) : Prop := ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
  adj m x a = true ∧ adj m x b = true ∧ adj m x c = true

theorem L11 (n m x1 x2 x3 : ℕ) : F11 n m x1 x2 x3 ↔ Big n m x2 := by
  simp only [F11, F10, F9, F8, F7, F6, F5, F4, F3, F2, F1, Big]
  constructor
  · rintro ⟨a, ha, hxa, b, hb, ⟨c, hc, hcb, hxc⟩, hba, hxb⟩
    exact ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc⟩
    exact ⟨a, ha, hxa, b, by omega, ⟨c, by omega, hcb, hxc⟩, hba, hxb⟩

theorem L22 (n m x1 x2 x3 : ℕ) : F22 n m x1 x2 x3 ↔ Big n m x1 := by
  simp only [F22, F21, F20, F19, F18, F17, F16, F15, F14, F13, F12, Big]
  constructor
  · rintro ⟨a, ha, hxa, b, hb, ⟨c, hc, hcb, hxc⟩, hba, hxb⟩
    exact ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc⟩
  · rintro ⟨a, b, c, hcb, hba, ha, hxa, hxb, hxc⟩
    exact ⟨a, ha, hxa, b, by omega, ⟨c, by omega, hcb, hxc⟩, hba, hxb⟩

theorem main :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.and 4 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.and 2 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 12 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 16 17, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 13 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 11 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 22 25, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 26 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 11 29, PEqualNP.UniformTemplate.Rule.and 23 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.and 22 32, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let big : ℕ → Prop := fun x => ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 33) t = true ↔
        big (PEqualNP.UniformTemplate.dig n t 1) ∧ ∃ u v w : ℕ, w < v ∧ v < u ∧ u < (PEqualNP.UniformTemplate.dig n t 1) ∧ big u ∧ big v ∧ big w) := by
  intro n m k hn hk
  dsimp only
  intro t ht
  rw [block_bit n 3 m _ ?np k hk _ 33 t ht]
  case np => intro i hi; simp at hi
  show gp (semRound n 3 m TT) 33 t = true ↔ _
  rw [sem_Q33 n m t, e33 n m hn t ht]
  simp only [F33, F32, F31, F30, F29, F28, F27, F26, F25, F24, F23, L11, L22]
  constructor
  · rintro ⟨hb, y, hy, hyx, hBy, u, hu, ⟨hBu, w, hw, hBw, hwu⟩, huy⟩
    exact ⟨hb, y, u, w, hwu, huy, hyx, hBy, hBu, hBw⟩
  · rintro ⟨hb, y, u, w, hwu, huy, hyx, hBy, hBu, hBw⟩
    have hy : y < n := lt_trans hyx (dig_lt n t 1 hn)
    exact ⟨hb, y, hy, hyx, hBy, u, by omega, ⟨hBu, w, by omega, hBw, hwu⟩, huy⟩

end PEqualNP.Outside.L_lib_25059_aux

theorem PEqualNP.Outside.L_lib_25059 :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 3, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.and 4 7, PEqualNP.UniformTemplate.Rule.ex 3 8, PEqualNP.UniformTemplate.Rule.and 2 9, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 12 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.and 16 17, PEqualNP.UniformTemplate.Rule.and 15 18, PEqualNP.UniformTemplate.Rule.ex 3 19, PEqualNP.UniformTemplate.Rule.and 13 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 11 23, PEqualNP.UniformTemplate.Rule.ex 2 24, PEqualNP.UniformTemplate.Rule.and 22 25, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 26 27, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.and 11 29, PEqualNP.UniformTemplate.Rule.and 23 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.and 22 32, PEqualNP.UniformTemplate.Rule.ex 1 33, PEqualNP.UniformTemplate.Rule.not 34]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let big : ℕ → Prop := fun x => ∃ a b c : ℕ, c < b ∧ b < a ∧ a < n ∧
      PEqualNP.UniformTemplate.adj m x a = true ∧ PEqualNP.UniformTemplate.adj m x b = true ∧ PEqualNP.UniformTemplate.adj m x c = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 33) t = true ↔
        big (PEqualNP.UniformTemplate.dig n t 1) ∧ ∃ u v w : ℕ, w < v ∧ v < u ∧ u < (PEqualNP.UniformTemplate.dig n t 1) ∧ big u ∧ big v ∧ big w) := by
  exact PEqualNP.Outside.L_lib_25059_aux.main
