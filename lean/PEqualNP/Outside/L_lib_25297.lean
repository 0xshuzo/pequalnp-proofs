import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25297_aux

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
def Q17 (n m t : ℕ) : Bool := decide (dig n t 2 < dig n t 1)
def F17 (n m x1 x2 x3 : ℕ) : Prop := x2 < x1
def Q18 (n m t : ℕ) : Bool := dig n t 2 == dig n t 1
def F18 (n m x1 x2 x3 : ℕ) : Prop := x2 = x1
def Q19 (n m t : ℕ) : Bool := !Q18 n m t
def F19 (n m x1 x2 x3 : ℕ) : Prop := ¬ F18 n m x1 x2 x3
def Q20 (n m t : ℕ) : Bool := adj m (dig n t 2) (dig n t 1)
def F20 (n m x1 x2 x3 : ℕ) : Prop := adj m x2 x1 = true
def Q21 (n m t : ℕ) : Bool := !Q20 n m t
def F21 (n m x1 x2 x3 : ℕ) : Prop := ¬ F20 n m x1 x2 x3
def Q22 (n m t : ℕ) : Bool := Q19 n m t && Q21 n m t
def F22 (n m x1 x2 x3 : ℕ) : Prop := F19 n m x1 x2 x3 ∧ F21 n m x1 x2 x3
def Q23 (n m t : ℕ) : Bool := dig n t 2 == dig n t 3
def F23 (n m x1 x2 x3 : ℕ) : Prop := x2 = x3
def Q24 (n m t : ℕ) : Bool := !Q23 n m t
def F24 (n m x1 x2 x3 : ℕ) : Prop := ¬ F23 n m x1 x2 x3
def Q25 (n m t : ℕ) : Bool := !Q11 n m t
def F25 (n m x1 x2 x3 : ℕ) : Prop := ¬ F11 n m x1 x2 x3
def Q26 (n m t : ℕ) : Bool := Q24 n m t && Q25 n m t
def F26 (n m x1 x2 x3 : ℕ) : Prop := F24 n m x1 x2 x3 ∧ F25 n m x1 x2 x3
def Q27 (n m t : ℕ) : Bool := Q22 n m t && Q26 n m t
def F27 (n m x1 x2 x3 : ℕ) : Prop := F22 n m x1 x2 x3 ∧ F26 n m x1 x2 x3
def Q28 (n m t : ℕ) : Bool := Q8 n m t && Q27 n m t
def F28 (n m x1 x2 x3 : ℕ) : Prop := F8 n m x1 x2 x3 ∧ F27 n m x1 x2 x3
def Q29 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 3 v < n ^ 3) && Q28 n m (setDig n t 3 v)
def F29 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F28 n m x1 x2 v
def Q30 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q29 n m (setDig n t 1 v)
def F30 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F29 n m v x2 x3
def Q31 (n m t : ℕ) : Bool := !Q30 n m t
def F31 (n m x1 x2 x3 : ℕ) : Prop := ¬ F30 n m x1 x2 x3
def Q32 (n m t : ℕ) : Bool := Q17 n m t && Q31 n m t
def F32 (n m x1 x2 x3 : ℕ) : Prop := F17 n m x1 x2 x3 ∧ F31 n m x1 x2 x3
def Q33 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q32 n m (setDig n t 2 v)
def F33 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F32 n m x1 v x3
def Q34 (n m t : ℕ) : Bool := !Q33 n m t
def F34 (n m x1 x2 x3 : ℕ) : Prop := ¬ F33 n m x1 x2 x3
def Q35 (n m t : ℕ) : Bool := Q16 n m t && Q34 n m t
def F35 (n m x1 x2 x3 : ℕ) : Prop := F16 n m x1 x2 x3 ∧ F34 n m x1 x2 x3
def Q36 (n m t : ℕ) : Bool := Q3 n m t && Q35 n m t
def F36 (n m x1 x2 x3 : ℕ) : Prop := F3 n m x1 x2 x3 ∧ F35 n m x1 x2 x3
def Q37 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q36 n m (setDig n t 1 v)
def F37 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F36 n m v x2 x3
def Q38 (n m t : ℕ) : Bool := decide (dig n t 1 < dig n t 2)
def F38 (n m x1 x2 x3 : ℕ) : Prop := x1 < x2
def Q39 (n m t : ℕ) : Bool := Q16 n m t && Q38 n m t
def F39 (n m x1 x2 x3 : ℕ) : Prop := F16 n m x1 x2 x3 ∧ F38 n m x1 x2 x3
def Q40 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q39 n m (setDig n t 1 v)
def F40 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F39 n m v x2 x3
def Q41 (n m t : ℕ) : Bool := !Q40 n m t
def F41 (n m x1 x2 x3 : ℕ) : Prop := ¬ F40 n m x1 x2 x3
def Q42 (n m t : ℕ) : Bool := Q31 n m t && Q41 n m t
def F42 (n m x1 x2 x3 : ℕ) : Prop := F31 n m x1 x2 x3 ∧ F41 n m x1 x2 x3
def Q43 (n m t : ℕ) : Bool := Q20 n m t && Q42 n m t
def F43 (n m x1 x2 x3 : ℕ) : Prop := F20 n m x1 x2 x3 ∧ F42 n m x1 x2 x3
def Q44 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 2 v < n ^ 3) && Q43 n m (setDig n t 2 v)
def F44 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F43 n m x1 v x3
def Q45 (n m t : ℕ) : Bool := Q8 n m t && Q35 n m t
def F45 (n m x1 x2 x3 : ℕ) : Prop := F8 n m x1 x2 x3 ∧ F35 n m x1 x2 x3
def Q46 (n m t : ℕ) : Bool := (List.range n).any fun v => decide (setDig n t 1 v < n ^ 3) && Q45 n m (setDig n t 1 v)
def F46 (n m x1 x2 x3 : ℕ) : Prop := ∃ v, v < n ∧ F45 n m v x2 x3
def Q47 (n m t : ℕ) : Bool := Q3 n m t && Q44 n m t
def F47 (n m x1 x2 x3 : ℕ) : Prop := F3 n m x1 x2 x3 ∧ F44 n m x1 x2 x3
def Q48 (n m t : ℕ) : Bool := Q37 n m t && Q47 n m t
def F48 (n m x1 x2 x3 : ℕ) : Prop := F37 n m x1 x2 x3 ∧ F47 n m x1 x2 x3
def Q49 (n m t : ℕ) : Bool := Q11 n m t && Q46 n m t
def F49 (n m x1 x2 x3 : ℕ) : Prop := F11 n m x1 x2 x3 ∧ F46 n m x1 x2 x3
def Q50 (n m t : ℕ) : Bool := Q37 n m t && Q49 n m t
def F50 (n m x1 x2 x3 : ℕ) : Prop := F37 n m x1 x2 x3 ∧ F49 n m x1 x2 x3

abbrev TT : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1, Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25, Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31, Rule.ex 2 32, Rule.not 33, Rule.and 16 34, Rule.and 3 35, Rule.ex 1 36, Rule.lt 1 2, Rule.and 16 38, Rule.ex 1 39, Rule.not 40, Rule.and 31 41, Rule.and 20 42, Rule.ex 2 43, Rule.and 8 35, Rule.ex 1 45, Rule.and 3 44, Rule.and 37 47, Rule.and 11 46, Rule.and 37 49]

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
  rw [gp_step n 3 m TT 17 (by decide) (by decide) (Rule.lt 2 1) rfl rfl]
  simp only [semRule, Q17]

theorem sem_Q18 (n m t : ℕ) : gp (semRound n 3 m TT) 18 t = Q18 n m t := by
  rw [gp_step n 3 m TT 18 (by decide) (by decide) (Rule.eq 2 1) rfl rfl]
  simp only [semRule, Q18]

theorem sem_Q19 (n m t : ℕ) : gp (semRound n 3 m TT) 19 t = Q19 n m t := by
  rw [gp_step n 3 m TT 19 (by decide) (by decide) (Rule.not 18) rfl rfl]
  simp only [semRule, Q19, sem_Q18]

theorem sem_Q20 (n m t : ℕ) : gp (semRound n 3 m TT) 20 t = Q20 n m t := by
  rw [gp_step n 3 m TT 20 (by decide) (by decide) (Rule.E 2 1) rfl rfl]
  simp only [semRule, Q20]

theorem sem_Q21 (n m t : ℕ) : gp (semRound n 3 m TT) 21 t = Q21 n m t := by
  rw [gp_step n 3 m TT 21 (by decide) (by decide) (Rule.not 20) rfl rfl]
  simp only [semRule, Q21, sem_Q20]

theorem sem_Q22 (n m t : ℕ) : gp (semRound n 3 m TT) 22 t = Q22 n m t := by
  rw [gp_step n 3 m TT 22 (by decide) (by decide) (Rule.and 19 21) rfl rfl]
  simp only [semRule, Q22, sem_Q19, sem_Q21]

theorem sem_Q23 (n m t : ℕ) : gp (semRound n 3 m TT) 23 t = Q23 n m t := by
  rw [gp_step n 3 m TT 23 (by decide) (by decide) (Rule.eq 2 3) rfl rfl]
  simp only [semRule, Q23]

theorem sem_Q24 (n m t : ℕ) : gp (semRound n 3 m TT) 24 t = Q24 n m t := by
  rw [gp_step n 3 m TT 24 (by decide) (by decide) (Rule.not 23) rfl rfl]
  simp only [semRule, Q24, sem_Q23]

theorem sem_Q25 (n m t : ℕ) : gp (semRound n 3 m TT) 25 t = Q25 n m t := by
  rw [gp_step n 3 m TT 25 (by decide) (by decide) (Rule.not 11) rfl rfl]
  simp only [semRule, Q25, sem_Q11]

theorem sem_Q26 (n m t : ℕ) : gp (semRound n 3 m TT) 26 t = Q26 n m t := by
  rw [gp_step n 3 m TT 26 (by decide) (by decide) (Rule.and 24 25) rfl rfl]
  simp only [semRule, Q26, sem_Q24, sem_Q25]

theorem sem_Q27 (n m t : ℕ) : gp (semRound n 3 m TT) 27 t = Q27 n m t := by
  rw [gp_step n 3 m TT 27 (by decide) (by decide) (Rule.and 22 26) rfl rfl]
  simp only [semRule, Q27, sem_Q22, sem_Q26]

theorem sem_Q28 (n m t : ℕ) : gp (semRound n 3 m TT) 28 t = Q28 n m t := by
  rw [gp_step n 3 m TT 28 (by decide) (by decide) (Rule.and 8 27) rfl rfl]
  simp only [semRule, Q28, sem_Q8, sem_Q27]

theorem sem_Q29 (n m t : ℕ) : gp (semRound n 3 m TT) 29 t = Q29 n m t := by
  rw [gp_step n 3 m TT 29 (by decide) (by decide) (Rule.ex 3 28) rfl rfl]
  simp only [semRule, Q29, sem_Q28]

theorem sem_Q30 (n m t : ℕ) : gp (semRound n 3 m TT) 30 t = Q30 n m t := by
  rw [gp_step n 3 m TT 30 (by decide) (by decide) (Rule.ex 1 29) rfl rfl]
  simp only [semRule, Q30, sem_Q29]

theorem sem_Q31 (n m t : ℕ) : gp (semRound n 3 m TT) 31 t = Q31 n m t := by
  rw [gp_step n 3 m TT 31 (by decide) (by decide) (Rule.not 30) rfl rfl]
  simp only [semRule, Q31, sem_Q30]

theorem sem_Q32 (n m t : ℕ) : gp (semRound n 3 m TT) 32 t = Q32 n m t := by
  rw [gp_step n 3 m TT 32 (by decide) (by decide) (Rule.and 17 31) rfl rfl]
  simp only [semRule, Q32, sem_Q17, sem_Q31]

theorem sem_Q33 (n m t : ℕ) : gp (semRound n 3 m TT) 33 t = Q33 n m t := by
  rw [gp_step n 3 m TT 33 (by decide) (by decide) (Rule.ex 2 32) rfl rfl]
  simp only [semRule, Q33, sem_Q32]

theorem sem_Q34 (n m t : ℕ) : gp (semRound n 3 m TT) 34 t = Q34 n m t := by
  rw [gp_step n 3 m TT 34 (by decide) (by decide) (Rule.not 33) rfl rfl]
  simp only [semRule, Q34, sem_Q33]

theorem sem_Q35 (n m t : ℕ) : gp (semRound n 3 m TT) 35 t = Q35 n m t := by
  rw [gp_step n 3 m TT 35 (by decide) (by decide) (Rule.and 16 34) rfl rfl]
  simp only [semRule, Q35, sem_Q16, sem_Q34]

theorem sem_Q36 (n m t : ℕ) : gp (semRound n 3 m TT) 36 t = Q36 n m t := by
  rw [gp_step n 3 m TT 36 (by decide) (by decide) (Rule.and 3 35) rfl rfl]
  simp only [semRule, Q36, sem_Q3, sem_Q35]

theorem sem_Q37 (n m t : ℕ) : gp (semRound n 3 m TT) 37 t = Q37 n m t := by
  rw [gp_step n 3 m TT 37 (by decide) (by decide) (Rule.ex 1 36) rfl rfl]
  simp only [semRule, Q37, sem_Q36]

theorem sem_Q38 (n m t : ℕ) : gp (semRound n 3 m TT) 38 t = Q38 n m t := by
  rw [gp_step n 3 m TT 38 (by decide) (by decide) (Rule.lt 1 2) rfl rfl]
  simp only [semRule, Q38]

theorem sem_Q39 (n m t : ℕ) : gp (semRound n 3 m TT) 39 t = Q39 n m t := by
  rw [gp_step n 3 m TT 39 (by decide) (by decide) (Rule.and 16 38) rfl rfl]
  simp only [semRule, Q39, sem_Q16, sem_Q38]

theorem sem_Q40 (n m t : ℕ) : gp (semRound n 3 m TT) 40 t = Q40 n m t := by
  rw [gp_step n 3 m TT 40 (by decide) (by decide) (Rule.ex 1 39) rfl rfl]
  simp only [semRule, Q40, sem_Q39]

theorem sem_Q41 (n m t : ℕ) : gp (semRound n 3 m TT) 41 t = Q41 n m t := by
  rw [gp_step n 3 m TT 41 (by decide) (by decide) (Rule.not 40) rfl rfl]
  simp only [semRule, Q41, sem_Q40]

theorem sem_Q42 (n m t : ℕ) : gp (semRound n 3 m TT) 42 t = Q42 n m t := by
  rw [gp_step n 3 m TT 42 (by decide) (by decide) (Rule.and 31 41) rfl rfl]
  simp only [semRule, Q42, sem_Q31, sem_Q41]

theorem sem_Q43 (n m t : ℕ) : gp (semRound n 3 m TT) 43 t = Q43 n m t := by
  rw [gp_step n 3 m TT 43 (by decide) (by decide) (Rule.and 20 42) rfl rfl]
  simp only [semRule, Q43, sem_Q20, sem_Q42]

theorem sem_Q44 (n m t : ℕ) : gp (semRound n 3 m TT) 44 t = Q44 n m t := by
  rw [gp_step n 3 m TT 44 (by decide) (by decide) (Rule.ex 2 43) rfl rfl]
  simp only [semRule, Q44, sem_Q43]

theorem sem_Q45 (n m t : ℕ) : gp (semRound n 3 m TT) 45 t = Q45 n m t := by
  rw [gp_step n 3 m TT 45 (by decide) (by decide) (Rule.and 8 35) rfl rfl]
  simp only [semRule, Q45, sem_Q8, sem_Q35]

theorem sem_Q46 (n m t : ℕ) : gp (semRound n 3 m TT) 46 t = Q46 n m t := by
  rw [gp_step n 3 m TT 46 (by decide) (by decide) (Rule.ex 1 45) rfl rfl]
  simp only [semRule, Q46, sem_Q45]

theorem sem_Q47 (n m t : ℕ) : gp (semRound n 3 m TT) 47 t = Q47 n m t := by
  rw [gp_step n 3 m TT 47 (by decide) (by decide) (Rule.and 3 44) rfl rfl]
  simp only [semRule, Q47, sem_Q3, sem_Q44]

theorem sem_Q48 (n m t : ℕ) : gp (semRound n 3 m TT) 48 t = Q48 n m t := by
  rw [gp_step n 3 m TT 48 (by decide) (by decide) (Rule.and 37 47) rfl rfl]
  simp only [semRule, Q48, sem_Q37, sem_Q47]

theorem sem_Q49 (n m t : ℕ) : gp (semRound n 3 m TT) 49 t = Q49 n m t := by
  rw [gp_step n 3 m TT 49 (by decide) (by decide) (Rule.and 11 46) rfl rfl]
  simp only [semRule, Q49, sem_Q11, sem_Q46]

theorem sem_Q50 (n m t : ℕ) : gp (semRound n 3 m TT) 50 t = Q50 n m t := by
  rw [gp_step n 3 m TT 50 (by decide) (by decide) (Rule.and 37 49) rfl rfl]
  simp only [semRule, Q50, sem_Q37, sem_Q49]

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

theorem e17 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q17 n m t = true ↔ F17 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q17, F17, decide_eq_true_eq]

theorem e18 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q18 n m t = true ↔ F18 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q18, F18, beq_iff_eq]

theorem e19 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q19 n m t = true ↔ F19 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q19 F19; rw [bnot_iff, e18 n m hn t ht]

theorem e20 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q20 n m t = true ↔ F20 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q20, F20]

theorem e21 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q21 n m t = true ↔ F21 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q21 F21; rw [bnot_iff, e20 n m hn t ht]

theorem e22 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q22 n m t = true ↔ F22 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q22 F22; rw [Bool.and_eq_true, e19 n m hn t ht, e21 n m hn t ht]

theorem e23 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q23 n m t = true ↔ F23 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q23, F23, beq_iff_eq]

theorem e24 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q24 n m t = true ↔ F24 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q24 F24; rw [bnot_iff, e23 n m hn t ht]

theorem e25 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q25 n m t = true ↔ F25 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q25 F25; rw [bnot_iff, e11 n m hn t ht]

theorem e26 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q26 n m t = true ↔ F26 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q26 F26; rw [Bool.and_eq_true, e24 n m hn t ht, e25 n m hn t ht]

theorem e27 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q27 n m t = true ↔ F27 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q27 F27; rw [Bool.and_eq_true, e22 n m hn t ht, e26 n m hn t ht]

theorem e28 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q28 n m t = true ↔ F28 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q28 F28; rw [Bool.and_eq_true, e8 n m hn t ht, e27 n m hn t ht]

theorem e29 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q29 n m t = true ↔ F29 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs3 (Q28 n m) (F28 n m) hn (e28 n m hn) t ht

theorem e30 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q30 n m t = true ↔ F30 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q29 n m) (F29 n m) hn (e29 n m hn) t ht

theorem e31 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q31 n m t = true ↔ F31 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q31 F31; rw [bnot_iff, e30 n m hn t ht]

theorem e32 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q32 n m t = true ↔ F32 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q32 F32; rw [Bool.and_eq_true, e17 n m hn t ht, e31 n m hn t ht]

theorem e33 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q33 n m t = true ↔ F33 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q32 n m) (F32 n m) hn (e32 n m hn) t ht

theorem e34 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q34 n m t = true ↔ F34 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q34 F34; rw [bnot_iff, e33 n m hn t ht]

theorem e35 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q35 n m t = true ↔ F35 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q35 F35; rw [Bool.and_eq_true, e16 n m hn t ht, e34 n m hn t ht]

theorem e36 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q36 n m t = true ↔ F36 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q36 F36; rw [Bool.and_eq_true, e3 n m hn t ht, e35 n m hn t ht]

theorem e37 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q37 n m t = true ↔ F37 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q36 n m) (F36 n m) hn (e36 n m hn) t ht

theorem e38 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q38 n m t = true ↔ F38 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t _ => by simp only [Q38, F38, decide_eq_true_eq]

theorem e39 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q39 n m t = true ↔ F39 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q39 F39; rw [Bool.and_eq_true, e16 n m hn t ht, e38 n m hn t ht]

theorem e40 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q40 n m t = true ↔ F40 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q39 n m) (F39 n m) hn (e39 n m hn) t ht

theorem e41 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q41 n m t = true ↔ F41 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q41 F41; rw [bnot_iff, e40 n m hn t ht]

theorem e42 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q42 n m t = true ↔ F42 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q42 F42; rw [Bool.and_eq_true, e31 n m hn t ht, e41 n m hn t ht]

theorem e43 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q43 n m t = true ↔ F43 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q43 F43; rw [Bool.and_eq_true, e20 n m hn t ht, e42 n m hn t ht]

theorem e44 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q44 n m t = true ↔ F44 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs2 (Q43 n m) (F43 n m) hn (e43 n m hn) t ht

theorem e45 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q45 n m t = true ↔ F45 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q45 F45; rw [Bool.and_eq_true, e8 n m hn t ht, e35 n m hn t ht]

theorem e46 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q46 n m t = true ↔ F46 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => exs1 (Q45 n m) (F45 n m) hn (e45 n m hn) t ht

theorem e47 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q47 n m t = true ↔ F47 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q47 F47; rw [Bool.and_eq_true, e3 n m hn t ht, e44 n m hn t ht]

theorem e48 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q48 n m t = true ↔ F48 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q48 F48; rw [Bool.and_eq_true, e37 n m hn t ht, e47 n m hn t ht]

theorem e49 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q49 n m t = true ↔ F49 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q49 F49; rw [Bool.and_eq_true, e11 n m hn t ht, e46 n m hn t ht]

theorem e50 (n m : ℕ) (hn : 1 ≤ n) : ∀ t, t < n ^ 3 → (Q50 n m t = true ↔ F50 n m (dig n t 1) (dig n t 2) (dig n t 3)) := fun t ht => by unfold Q50 F50; rw [Bool.and_eq_true, e37 n m hn t ht, e49 n m hn t ht]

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

theorem main :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 48) t = true ↔
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) = true ∧ N (PEqualNP.UniformTemplate.dig n t 1) ∧ N (PEqualNP.UniformTemplate.dig n t 2))) ∧
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 50) t = true ↔
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) (PEqualNP.UniformTemplate.dig n t 3) = true ∧ N (PEqualNP.UniformTemplate.dig n t 3) ∧ N (PEqualNP.UniformTemplate.dig n t 2))) := by
  intro n m k hn hk
  dsimp only
  intro t ht
  constructor
  · rw [block_bit n 3 m _ ?np k hk _ 48 t ht]
    case np => intro i hi; simp at hi
    show gp (semRound n 3 m TT) 48 t = true ↔ _
    rw [sem_Q48 n m t, e48 n m hn t ht]
    exact N48 n m (dig n t 1) (dig n t 2) (dig n t 3)
  · rw [block_bit n 3 m _ ?np k hk _ 50 t ht]
    case np => intro i hi; simp at hi
    show gp (semRound n 3 m TT) 50 t = true ↔ _
    rw [sem_Q50 n m t, e50 n m hn t ht]
    exact N50 n m (dig n t 1) (dig n t 2) (dig n t 3)

end PEqualNP.Outside.L_lib_25297_aux

theorem PEqualNP.Outside.L_lib_25297 :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
    let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
      PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
    let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
    ∀ t : ℕ, t < n ^ 3 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 48) t = true ↔
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) = true ∧ N (PEqualNP.UniformTemplate.dig n t 1) ∧ N (PEqualNP.UniformTemplate.dig n t 2))) ∧
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 50) t = true ↔
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) (PEqualNP.UniformTemplate.dig n t 3) = true ∧ N (PEqualNP.UniformTemplate.dig n t 3) ∧ N (PEqualNP.UniformTemplate.dig n t 2))) := by
  exact PEqualNP.Outside.L_lib_25297_aux.main
