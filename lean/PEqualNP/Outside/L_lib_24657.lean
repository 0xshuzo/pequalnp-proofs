import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24657_aux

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

def Q1 (n t : ℕ) : Bool := decide (dig n t 1 < dig n t 2)
def Q2 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 2)
def Q3 (n m t : ℕ) : Bool := !Q2 n m t
def Q4 (n m t : ℕ) : Bool := Q1 n t && Q3 n m t
def Q5 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 1 v < n ^ 2) && Q4 n m (setDig n t 1 v)
def Q6 (n m t : ℕ) : Bool := !Q5 n m t
def Q7 (n t : ℕ) : Bool := decide (dig n t 2 < dig n t 1)
def Q8 (n m t : ℕ) : Bool := Q3 n m t && Q7 n t
def Q9 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 2 v < n ^ 2) && Q8 n m (setDig n t 2 v)
def Q10 (n m t : ℕ) : Bool := !Q9 n m t
def Q11 (n m t : ℕ) : Bool := Q6 n m t && Q7 n t
def Q12 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 2 v < n ^ 2) && Q11 n m (setDig n t 2 v)
def Q13 (n m t : ℕ) : Bool := Q10 n m t && Q12 n m t
def Q14 (n m t : ℕ) : Bool := Q1 n t && Q13 n m t
def Q15 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 1 v < n ^ 2) && Q14 n m (setDig n t 1 v)
def Q16 (n m t : ℕ) : Bool := Q6 n m t && Q15 n m t
def Q17 (n m t : ℕ) : Bool := Q7 n t && Q16 n m t
def Q18 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 2 v < n ^ 2) && Q17 n m (setDig n t 2 v)
def Q19 (n m t : ℕ) : Bool := Q10 n m t && Q18 n m t

abbrev Ld (m x : ℕ) : Prop := ∀ u, u < x → adj m u x = true

abbrev TT : List Rule := [Rule.lt 1 2, Rule.E 1 2, Rule.not 2, Rule.and 1 3, Rule.ex 1 4, Rule.not 5, Rule.lt 2 1, Rule.and 3 7, Rule.ex 2 8, Rule.not 9, Rule.and 6 7, Rule.ex 2 11, Rule.and 10 12, Rule.and 1 13, Rule.ex 1 14, Rule.and 6 15, Rule.and 7 16, Rule.ex 2 17, Rule.and 10 18, Rule.ex 1 19, Rule.not 20]

theorem sem_Q1 (n m t : ℕ) : gp (semRound n 2 m TT) 1 t = Q1 n t := by
  rw [gp_step n 2 m TT 1 (by decide) (by decide) (Rule.lt 1 2) rfl rfl]
  simp only [semRule, Q1]

theorem sem_Q2 (n m t : ℕ) : gp (semRound n 2 m TT) 2 t = Q2 n m t := by
  rw [gp_step n 2 m TT 2 (by decide) (by decide) (Rule.E 1 2) rfl rfl]
  simp only [semRule, Q2]

theorem sem_Q3 (n m t : ℕ) : gp (semRound n 2 m TT) 3 t = Q3 n m t := by
  rw [gp_step n 2 m TT 3 (by decide) (by decide) (Rule.not 2) rfl rfl]
  simp only [semRule, Q3, sem_Q2]

theorem sem_Q4 (n m t : ℕ) : gp (semRound n 2 m TT) 4 t = Q4 n m t := by
  rw [gp_step n 2 m TT 4 (by decide) (by decide) (Rule.and 1 3) rfl rfl]
  simp only [semRule, Q4, sem_Q1, sem_Q3]

theorem sem_Q5 (n m t : ℕ) : gp (semRound n 2 m TT) 5 t = Q5 n m t := by
  rw [gp_step n 2 m TT 5 (by decide) (by decide) (Rule.ex 1 4) rfl rfl]
  simp only [semRule, Q5, sem_Q4]

theorem sem_Q6 (n m t : ℕ) : gp (semRound n 2 m TT) 6 t = Q6 n m t := by
  rw [gp_step n 2 m TT 6 (by decide) (by decide) (Rule.not 5) rfl rfl]
  simp only [semRule, Q6, sem_Q5]

theorem sem_Q7 (n m t : ℕ) : gp (semRound n 2 m TT) 7 t = Q7 n t := by
  rw [gp_step n 2 m TT 7 (by decide) (by decide) (Rule.lt 2 1) rfl rfl]
  simp only [semRule, Q7]

theorem sem_Q8 (n m t : ℕ) : gp (semRound n 2 m TT) 8 t = Q8 n m t := by
  rw [gp_step n 2 m TT 8 (by decide) (by decide) (Rule.and 3 7) rfl rfl]
  simp only [semRule, Q8, sem_Q3, sem_Q7]

theorem sem_Q9 (n m t : ℕ) : gp (semRound n 2 m TT) 9 t = Q9 n m t := by
  rw [gp_step n 2 m TT 9 (by decide) (by decide) (Rule.ex 2 8) rfl rfl]
  simp only [semRule, Q9, sem_Q8]

theorem sem_Q10 (n m t : ℕ) : gp (semRound n 2 m TT) 10 t = Q10 n m t := by
  rw [gp_step n 2 m TT 10 (by decide) (by decide) (Rule.not 9) rfl rfl]
  simp only [semRule, Q10, sem_Q9]

theorem sem_Q11 (n m t : ℕ) : gp (semRound n 2 m TT) 11 t = Q11 n m t := by
  rw [gp_step n 2 m TT 11 (by decide) (by decide) (Rule.and 6 7) rfl rfl]
  simp only [semRule, Q11, sem_Q6, sem_Q7]

theorem sem_Q12 (n m t : ℕ) : gp (semRound n 2 m TT) 12 t = Q12 n m t := by
  rw [gp_step n 2 m TT 12 (by decide) (by decide) (Rule.ex 2 11) rfl rfl]
  simp only [semRule, Q12, sem_Q11]

theorem sem_Q13 (n m t : ℕ) : gp (semRound n 2 m TT) 13 t = Q13 n m t := by
  rw [gp_step n 2 m TT 13 (by decide) (by decide) (Rule.and 10 12) rfl rfl]
  simp only [semRule, Q13, sem_Q10, sem_Q12]

theorem sem_Q14 (n m t : ℕ) : gp (semRound n 2 m TT) 14 t = Q14 n m t := by
  rw [gp_step n 2 m TT 14 (by decide) (by decide) (Rule.and 1 13) rfl rfl]
  simp only [semRule, Q14, sem_Q1, sem_Q13]

theorem sem_Q15 (n m t : ℕ) : gp (semRound n 2 m TT) 15 t = Q15 n m t := by
  rw [gp_step n 2 m TT 15 (by decide) (by decide) (Rule.ex 1 14) rfl rfl]
  simp only [semRule, Q15, sem_Q14]

theorem sem_Q16 (n m t : ℕ) : gp (semRound n 2 m TT) 16 t = Q16 n m t := by
  rw [gp_step n 2 m TT 16 (by decide) (by decide) (Rule.and 6 15) rfl rfl]
  simp only [semRule, Q16, sem_Q6, sem_Q15]

theorem sem_Q17 (n m t : ℕ) : gp (semRound n 2 m TT) 17 t = Q17 n m t := by
  rw [gp_step n 2 m TT 17 (by decide) (by decide) (Rule.and 7 16) rfl rfl]
  simp only [semRule, Q17, sem_Q7, sem_Q16]

theorem sem_Q18 (n m t : ℕ) : gp (semRound n 2 m TT) 18 t = Q18 n m t := by
  rw [gp_step n 2 m TT 18 (by decide) (by decide) (Rule.ex 2 17) rfl rfl]
  simp only [semRule, Q18, sem_Q17]

theorem sem_Q19 (n m t : ℕ) : gp (semRound n 2 m TT) 19 t = Q19 n m t := by
  rw [gp_step n 2 m TT 19 (by decide) (by decide) (Rule.and 10 18) rfl rfl]
  simp only [semRule, Q19, sem_Q10, sem_Q18]

theorem main :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.ex 2 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.and 10 12, PEqualNP.UniformTemplate.Rule.and 1 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.and 6 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 10 18, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.not 20]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 19) t = true ↔
        lead (PEqualNP.UniformTemplate.dig n t 1) ∧ ∃ b c d : ℕ, d < c ∧ c < b ∧ b < (PEqualNP.UniformTemplate.dig n t 1) ∧ lead b ∧ lead c ∧ lead d) := by
  intro n m k hn hk
  dsimp only
  have e6 : ∀ t, t < n ^ 2 → (Q6 n m t = true ↔ Ld m (dig n t 2)) := by
    intro t ht
    have h5 : Q5 n m t = true ↔ ∃ v, v < n ∧ v < dig n t 2 ∧ adj m v (dig n t 2) = false := by
      unfold Q5
      rw [any_ex2 n t 1 (Q4 n m) hn le_rfl (by norm_num) ht]
      constructor
      · rintro ⟨v, hv, h⟩
        simp only [Q4, Q1, Q3, Q2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        rw [d11 n t v hn hv, d12 n t v hn hv] at h
        exact ⟨v, hv, h.1, h.2⟩
      · rintro ⟨v, hv, h1, h2⟩
        refine ⟨v, hv, ?_⟩
        simp only [Q4, Q1, Q3, Q2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        rw [d11 n t v hn hv, d12 n t v hn hv]
        exact ⟨h1, h2⟩
    unfold Q6
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h5]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, lt_trans hu (dig_lt n t 2 hn), hu, by simpa using hc⟩
    · rintro h ⟨v, hv, hv2, hadj⟩
      rw [h v hv2] at hadj
      exact absurd hadj (by decide)
  have e10 : ∀ t, t < n ^ 2 → (Q10 n m t = true ↔ Ld m (dig n t 1)) := by
    intro t ht
    have h9 : Q9 n m t = true ↔ ∃ v, v < n ∧ adj m (dig n t 1) v = false ∧ v < dig n t 1 := by
      unfold Q9
      rw [any_ex2 n t 2 (Q8 n m) hn (by norm_num) le_rfl ht]
      constructor
      · rintro ⟨v, hv, h⟩
        simp only [Q8, Q7, Q3, Q2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        rw [d21 n t v hn hv, d22 n t v hn hv] at h
        exact ⟨v, hv, h.1, h.2⟩
      · rintro ⟨v, hv, h1, h2⟩
        refine ⟨v, hv, ?_⟩
        simp only [Q8, Q7, Q3, Q2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        rw [d21 n t v hn hv, d22 n t v hn hv]
        exact ⟨h1, h2⟩
    unfold Q10
    rw [Bool.not_eq_true', ← Bool.not_eq_true, h9]
    constructor
    · intro h u hu
      by_contra hc
      exact h ⟨u, lt_trans hu (dig_lt n t 1 hn), by rw [adj_symm]; simpa using hc, hu⟩
    · rintro h ⟨v, hv, hadj, hvx⟩
      rw [adj_symm, h v hvx] at hadj
      exact absurd hadj (by decide)
  have e12 : ∀ t, t < n ^ 2 → (Q12 n m t = true ↔ ∃ b, b < n ∧ Ld m b ∧ b < dig n t 1) := by
    intro t ht
    unfold Q12
    rw [any_ex2 n t 2 (Q11 n m) hn (by norm_num) le_rfl ht]
    constructor
    · rintro ⟨b, hb, h⟩
      have hs := setDig_lt n t 2 b 2 hn (by norm_num) le_rfl hb ht
      simp only [Q11, Q7, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [e6 _ hs, d22 n t b hn hb, d21 n t b hn hb] at h
      exact ⟨b, hb, h.1, h.2⟩
    · rintro ⟨b, hb, h1, h2⟩
      have hs := setDig_lt n t 2 b 2 hn (by norm_num) le_rfl hb ht
      refine ⟨b, hb, ?_⟩
      simp only [Q11, Q7, Bool.and_eq_true, decide_eq_true_eq]
      rw [e6 _ hs, d22 n t b hn hb, d21 n t b hn hb]
      exact ⟨h1, h2⟩
  have e13 : ∀ t, t < n ^ 2 → (Q13 n m t = true ↔
      Ld m (dig n t 1) ∧ ∃ b, b < n ∧ Ld m b ∧ b < dig n t 1) := by
    intro t ht
    unfold Q13
    rw [Bool.and_eq_true, e10 t ht, e12 t ht]
  have e15 : ∀ t, t < n ^ 2 → (Q15 n m t = true ↔
      ∃ c, c < n ∧ c < dig n t 2 ∧ (Ld m c ∧ ∃ b, b < n ∧ Ld m b ∧ b < c)) := by
    intro t ht
    unfold Q15
    rw [any_ex2 n t 1 (Q14 n m) hn le_rfl (by norm_num) ht]
    constructor
    · rintro ⟨c, hc, h⟩
      have hs := setDig_lt n t 1 c 2 hn le_rfl (by norm_num) hc ht
      simp only [Q14, Q1, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [e13 _ hs, d11 n t c hn hc, d12 n t c hn hc] at h
      exact ⟨c, hc, h.1, h.2⟩
    · rintro ⟨c, hc, h1, h2⟩
      have hs := setDig_lt n t 1 c 2 hn le_rfl (by norm_num) hc ht
      refine ⟨c, hc, ?_⟩
      simp only [Q14, Q1, Bool.and_eq_true, decide_eq_true_eq]
      rw [e13 _ hs, d11 n t c hn hc, d12 n t c hn hc]
      exact ⟨h1, h2⟩
  have e16 : ∀ t, t < n ^ 2 → (Q16 n m t = true ↔ Ld m (dig n t 2) ∧
      ∃ c, c < n ∧ c < dig n t 2 ∧ (Ld m c ∧ ∃ b, b < n ∧ Ld m b ∧ b < c)) := by
    intro t ht
    unfold Q16
    rw [Bool.and_eq_true, e6 t ht, e15 t ht]
  have e18 : ∀ t, t < n ^ 2 → (Q18 n m t = true ↔ ∃ b, b < n ∧ b < dig n t 1 ∧ (Ld m b ∧
      ∃ c, c < n ∧ c < b ∧ (Ld m c ∧ ∃ d, d < n ∧ Ld m d ∧ d < c))) := by
    intro t ht
    unfold Q18
    rw [any_ex2 n t 2 (Q17 n m) hn (by norm_num) le_rfl ht]
    constructor
    · rintro ⟨b, hb, h⟩
      have hs := setDig_lt n t 2 b 2 hn (by norm_num) le_rfl hb ht
      simp only [Q17, Q7, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [e16 _ hs, d22 n t b hn hb, d21 n t b hn hb] at h
      exact ⟨b, hb, h.1, h.2⟩
    · rintro ⟨b, hb, h1, h2⟩
      have hs := setDig_lt n t 2 b 2 hn (by norm_num) le_rfl hb ht
      refine ⟨b, hb, ?_⟩
      simp only [Q17, Q7, Bool.and_eq_true, decide_eq_true_eq]
      rw [e16 _ hs, d22 n t b hn hb, d21 n t b hn hb]
      exact ⟨h1, h2⟩
  intro t ht
  rw [block_bit n 2 m _ ?np k hk _ 19 t ht]
  case np => intro i hi; simp at hi
  show gp (semRound n 2 m TT) 19 t = true ↔ Ld m (dig n t 1) ∧
    ∃ b c d, d < c ∧ c < b ∧ b < dig n t 1 ∧ Ld m b ∧ Ld m c ∧ Ld m d
  rw [sem_Q19 n m t]
  unfold Q19
  rw [Bool.and_eq_true, e10 t ht, e18 t ht]
  constructor
  · rintro ⟨hx, b, hb, hbx, hLb, c, hc, hcb, hLc, d, hd, hLd, hdc⟩
    exact ⟨hx, b, c, d, hdc, hcb, hbx, hLb, hLc, hLd⟩
  · rintro ⟨hx, b, c, d, hdc, hcb, hbx, hLb, hLc, hLd⟩
    have hb : b < n := lt_trans hbx (dig_lt n t 1 hn)
    exact ⟨hx, b, hb, hbx, hLb, c, by omega, hcb, hLc, d, by omega, hLd, hdc⟩

end PEqualNP.Outside.L_lib_24657_aux

theorem PEqualNP.Outside.L_lib_24657 :
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.and 1 3, PEqualNP.UniformTemplate.Rule.ex 1 4, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.and 3 7, PEqualNP.UniformTemplate.Rule.ex 2 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 2 11, PEqualNP.UniformTemplate.Rule.and 10 12, PEqualNP.UniformTemplate.Rule.and 1 13, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.and 6 15, PEqualNP.UniformTemplate.Rule.and 7 16, PEqualNP.UniformTemplate.Rule.ex 2 17, PEqualNP.UniformTemplate.Rule.and 10 18, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.not 20]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    let lead : ℕ → Prop := fun x => ∀ u : ℕ, u < x → PEqualNP.UniformTemplate.adj m u x = true
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 19) t = true ↔
        lead (PEqualNP.UniformTemplate.dig n t 1) ∧ ∃ b c d : ℕ, d < c ∧ c < b ∧ b < (PEqualNP.UniformTemplate.dig n t 1) ∧ lead b ∧ lead c ∧ lead d) := by
  exact PEqualNP.Outside.L_lib_24657_aux.main
