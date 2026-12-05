import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24587_aux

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

def TR : List Rule := [Rule.E 1 2, Rule.lt 2 1, Rule.and 1 2, Rule.ex 2 3, Rule.lt 1 2, Rule.and 1 5,
  Rule.and 6 4, Rule.ex 1 7, Rule.and 3 8, Rule.ex 2 9, Rule.ex 1 10, Rule.not 11]

def P1 (n m t : ℕ) : Bool := adj m (dig n t 1) (dig n t 2)
def P2 (n t : ℕ) : Bool := decide (dig n t 2 < dig n t 1)
def P3 (n m t : ℕ) : Bool := P1 n m t && P2 n t
def P4 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 2 v < n ^ 2) && P3 n m (setDig n t 2 v)
def P5 (n t : ℕ) : Bool := decide (dig n t 1 < dig n t 2)
def P6 (n m t : ℕ) : Bool := P1 n m t && P5 n t
def P7 (n m t : ℕ) : Bool := P6 n m t && P4 n m t
def P8 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 1 v < n ^ 2) && P7 n m (setDig n t 1 v)
def P9 (n m t : ℕ) : Bool := P3 n m t && P8 n m t
def P10 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 2 v < n ^ 2) && P9 n m (setDig n t 2 v)
def P11 (n m t : ℕ) : Bool :=
  (List.range n).any fun v => decide (setDig n t 1 v < n ^ 2) && P10 n m (setDig n t 1 v)
def P12 (n m t : ℕ) : Bool := !P11 n m t

abbrev Aq (n m x : ℕ) : Prop := ∃ w, w < n ∧ adj m x w = true ∧ w < x
abbrev Bq (n m y : ℕ) : Prop := ∃ x, x < n ∧ adj m x y = true ∧ x < y ∧ Aq n m x
abbrev Cq (n m u : ℕ) : Prop := ∃ v, v < n ∧ adj m u v = true ∧ v < u ∧ Bq n m v

open Classical in
noncomputable def colq (n m u : ℕ) : ℕ := if Bq n m u then 2 else if Aq n m u then 1 else 0

theorem colq_B {n m u : ℕ} (h : Bq n m u) : colq n m u = 2 := by unfold colq; rw [if_pos h]
theorem colq_A {n m u : ℕ} (h1 : ¬ Bq n m u) (h2 : Aq n m u) : colq n m u = 1 := by
  unfold colq; rw [if_neg h1, if_pos h2]
theorem colq_0 {n m u : ℕ} (h1 : ¬ Bq n m u) (h2 : ¬ Aq n m u) : colq n m u = 0 := by
  unfold colq; rw [if_neg h1, if_neg h2]
theorem colq_lt (n m u : ℕ) : colq n m u < 3 := by unfold colq; split_ifs <;> norm_num

theorem main :
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ rules.length ≤ 24 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true →
        PEqualNP.UniformTemplate.adj m u w = true) →
      PEqualNP.UniformTemplate.answer n 2 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  refine ⟨TR, by decide, by decide, ?_⟩
  intro n m hn htrans
  have hnp : NoPrev TR := by intro i hi; simp [TR] at hi
  have hne : TR ≠ [] := by simp [TR]
  have hsem : ∀ t, gp (semRound n 2 m TR) TR.length t = P12 n m t := fun t => rfl
  have h4 : ∀ t, t < n ^ 2 → (P4 n m t = true ↔ Aq n m (dig n t 1)) := by
    intro t ht
    unfold P4
    rw [any_ex2 n t 2 (P3 n m) hn (by norm_num) le_rfl ht]
    constructor
    · rintro ⟨w, hw, h⟩
      simp only [P3, P1, P2, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [d21 n t w hn hw, d22 n t w hn hw] at h
      exact ⟨w, hw, h.1, h.2⟩
    · rintro ⟨w, hw, h1, h2⟩
      refine ⟨w, hw, ?_⟩
      simp only [P3, P1, P2, Bool.and_eq_true, decide_eq_true_eq]
      rw [d21 n t w hn hw, d22 n t w hn hw]
      exact ⟨h1, h2⟩
  have h8 : ∀ t, t < n ^ 2 → (P8 n m t = true ↔ Bq n m (dig n t 2)) := by
    intro t ht
    unfold P8
    rw [any_ex2 n t 1 (P7 n m) hn le_rfl (by norm_num) ht]
    constructor
    · rintro ⟨x, hx, h⟩
      simp only [P7, P6, P1, P5, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h4 _ (setDig_lt n t 1 x 2 hn le_rfl (by norm_num) hx ht), d11 n t x hn hx,
        d12 n t x hn hx] at h
      exact ⟨x, hx, h.1.1, h.1.2, h.2⟩
    · rintro ⟨x, hx, h1, h2, h3⟩
      refine ⟨x, hx, ?_⟩
      simp only [P7, P6, P1, P5, Bool.and_eq_true, decide_eq_true_eq]
      rw [h4 _ (setDig_lt n t 1 x 2 hn le_rfl (by norm_num) hx ht), d11 n t x hn hx, d12 n t x hn hx]
      exact ⟨⟨h1, h2⟩, h3⟩
  have h10 : ∀ t, t < n ^ 2 → (P10 n m t = true ↔ Cq n m (dig n t 1)) := by
    intro t ht
    unfold P10
    rw [any_ex2 n t 2 (P9 n m) hn (by norm_num) le_rfl ht]
    constructor
    · rintro ⟨v, hv, h⟩
      simp only [P9, P3, P1, P2, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h8 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d21 n t v hn hv,
        d22 n t v hn hv] at h
      exact ⟨v, hv, h.1.1, h.1.2, h.2⟩
    · rintro ⟨v, hv, h1, h2, h3⟩
      refine ⟨v, hv, ?_⟩
      simp only [P9, P3, P1, P2, Bool.and_eq_true, decide_eq_true_eq]
      rw [h8 _ (setDig_lt n t 2 v 2 hn (by norm_num) le_rfl hv ht), d21 n t v hn hv, d22 n t v hn hv]
      exact ⟨⟨h1, h2⟩, h3⟩
  have h11 : ∀ t, t < n ^ 2 → (P11 n m t = true ↔ ∃ u, u < n ∧ Cq n m u) := by
    intro t ht
    unfold P11
    rw [any_ex2 n t 1 (P10 n m) hn le_rfl (by norm_num) ht]
    constructor
    · rintro ⟨u, hu, h⟩
      rw [h10 _ (setDig_lt n t 1 u 2 hn le_rfl (by norm_num) hu ht), d11 n t u hn hu] at h
      exact ⟨u, hu, h⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u, hu, ?_⟩
      rw [h10 _ (setDig_lt n t 1 u 2 hn le_rfl (by norm_num) hu ht), d11 n t u hn hu]
      exact h
  have h12 : ∀ t, t < n ^ 2 → (P12 n m t = true ↔ ¬ ∃ u, u < n ∧ Cq n m u) := by
    intro t ht
    rw [← h11 t ht]
    unfold P12
    cases P11 n m t <;> simp
  rw [Bool.eq_iff_iff, answer_iff n 2 m TR hn hne hnp, threeCol_iff]
  constructor
  · intro hall
    have h0 := hall 0 (pow_pos hn 2)
    rw [hsem 0] at h0
    have hnc := (h12 0 (pow_pos hn 2)).mp h0
    refine ⟨colq n m, fun u _ => colq_lt n m u, ?_⟩
    have key : ∀ a b, a < n → b < n → adj m a b = true → b < a → colq n m a ≠ colq n m b := by
      intro a b ha hb hab hba
      have nB : ¬ Bq n m b := by
        rintro ⟨x, hx, hxb, hxb', w, hw, hxw, hwx⟩
        exact hnc ⟨a, ha, b, hb, hab, hba, x, hx, hxb, hxb', w, hw, hxw, hwx⟩
      have hA : Aq n m a := ⟨b, hb, hab, hba⟩
      by_cases hAb : Aq n m b
      · have hBa : Bq n m a := ⟨b, hb, by rw [adj_symm]; exact hab, hba, hAb⟩
        rw [colq_B hBa, colq_A nB hAb]; decide
      · rw [colq_0 nB hAb]
        by_cases hBa : Bq n m a
        · rw [colq_B hBa]; decide
        · rw [colq_A hBa hA]; decide
    intro u v hu hv huv
    rcases lt_or_gt_of_ne (adj_ne huv) with h | h
    · exact (key v u hv hu (by rw [adj_symm]; exact huv) h).symm
    · exact key u v hu hv huv h
  · rintro ⟨col, hcol, hprop⟩ t ht
    rw [hsem t, h12 t ht]
    rintro ⟨a, ha, b, hb, hab, hba, c, hc, hcb, hcb', d, hd, hcd, hdc⟩
    have hbc : adj m b c = true := by rw [adj_symm]; exact hcb
    have hac := htrans a b c ha hb hc (by omega) hab hbc
    have hbd := htrans b c d hb hc hd (by omega) hbc hcd
    have had := htrans a c d ha hc hd (by omega) hac hcd
    have e1 := hprop a b ha hb hab
    have e2 := hprop a c ha hc hac
    have e3 := hprop a d ha hd had
    have e4 := hprop b c hb hc hbc
    have e5 := hprop b d hb hd hbd
    have e6 := hprop c d hc hd hcd
    have := hcol a ha
    have := hcol b hb
    have := hcol c hc
    have := hcol d hd
    omega

end PEqualNP.Outside.L_lib_24587_aux

theorem PEqualNP.Outside.L_lib_24587 :
  ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 2 true rules = true ∧ rules.length ≤ 24 ∧
    ∀ n m : ℕ, 1 ≤ n →
      (∀ u v w : ℕ, u < n → v < n → w < n → u ≠ w →
        PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true →
        PEqualNP.UniformTemplate.adj m u w = true) →
      PEqualNP.UniformTemplate.answer n 2 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  exact PEqualNP.Outside.L_lib_24587_aux.main
