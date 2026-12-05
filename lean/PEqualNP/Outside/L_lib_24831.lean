import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24831_aux
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          simp [h3, h1]

theorem qA {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hij : j < i) :
    (L + n ^ i * Y) / n ^ j % n = L / n ^ j % n := by
  have hp : n ^ i = n ^ j * (n * n ^ (i - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hn j), mul_assoc,
    Nat.add_mul_mod_self_left]

theorem qB {n L i : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) :
    (L + n ^ i * Y) / n ^ i = Y := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hn i), Nat.div_eq_of_lt hL, zero_add]

theorem qC {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) (hij : i < j) :
    (L + n ^ i * Y) / n ^ j = Y / n / n ^ (j - i - 1) := by
  have hp : n ^ j = n ^ i * n * n ^ (j - i - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, qB Y hn hL]

theorem setDig_spec {n t r a v : Nat} (hn : 0 < n) (ht : t < n ^ r) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) :
    setDig n t a v < n ^ r ∧ dig n (setDig n t a v) a = v ∧
    ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hform : setDig n t a v =
      t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / n ^ (a - 1) / n)) := by
    have h1 := Nat.mod_add_div t (n ^ (a - 1))
    have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
    unfold setDig dig
    rw [← h2, mul_add] at h1
    rw [mul_add, mul_comm (t / n ^ (a - 1) % n) (n ^ (a - 1)), mul_comm v (n ^ (a - 1))]
    generalize n ^ (a - 1) * (t / n ^ (a - 1) % n) = X at h1 ⊢
    generalize n ^ (a - 1) * (n * (t / n ^ (a - 1) / n)) = Z at h1 ⊢
    generalize n ^ (a - 1) * v = W at h1 ⊢
    generalize t % n ^ (a - 1) = L at h1 ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hra : a - 1 < r := by omega
    have e1 : setDig n t a v / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      rw [hform, qC _ hn hL hra, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
    have e2 : t / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      conv_lhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL hra]
    have e3 : t / n ^ r = 0 := Nat.div_eq_of_lt ht
    by_contra hc
    push_neg at hc
    have := Nat.div_pos hc (pow_pos hn r)
    omega
  · unfold dig
    rw [hform, qB _ hn hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · intro b hb1 hba
    unfold dig
    rw [hform]
    have hne : b - 1 ≠ a - 1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [qA _ hn h]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qA _ hn h]
    · rw [qC _ hn hL h, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL h]

theorem bnot {N t : Nat} (x : Nat) (ht : t < N) :
    ((2 ^ N - 1) ^^^ x).testBit t = !x.testBit t := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [ht]

theorem bex {n N t : Nat} (w a : Nat) (ht : t < N) :
    (maskOf N fun t => (List.range n).any fun v => w.testBit (setDig n t a v)).testBit t = true ↔
      ∃ v, v < n ∧ w.testBit (setDig n t a v) = true := by
  rw [tb_maskOf]
  simp [ht]

theorem fold_pre (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    ∃ ys, rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ ys
  | [], cur => ⟨[], by simp⟩
  | rl :: rest, cur => by
    obtain ⟨ys, h⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: ys, by rw [List.foldl_cons, h]; simp⟩

theorem fold_spec (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat) (j : Nat)
    (rl : Rule), rs[j]? = some rl →
    (rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).getD (cur.length + j) 0 =
      evalRule n r m prv
        ((rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).take (cur.length + j)) rl
  | [], _, _, _, h => by simp at h
  | a :: rest, cur, 0, rl, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨ys, hy⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur a])
    rw [List.foldl_cons, hy]
    simp [List.getD_eq_getElem?_getD]
  | a :: rest, cur, j + 1, rl, h => by
    rw [List.getElem?_cons_succ] at h
    rw [List.foldl_cons, show cur.length + (j + 1) = (cur ++ [evalRule n r m prv cur a]).length + j by
      simp only [List.length_append, List.length_singleton]; omega]
    exact fold_spec n r m prv rest _ j rl h

theorem round_spec (n r m : Nat) (rules : List Rule) (s : List Nat) (j : Nat) (rl : Rule)
    (h : rules[j]? = some rl) :
    getRel (UniformTemplate.round n r m rules s) (j + 1) =
      evalRule n r m s ((UniformTemplate.round n r m rules s).take j) rl := by
  have := fold_spec n r m s rules [] j rl h
  simp only [List.length_nil, Nat.zero_add] at this
  show (UniformTemplate.round n r m rules s).getD (j + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  exact this

theorem getRel_take (l : List Nat) {i j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ j) :
    getRel (l.take j) i = getRel l i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem iter_round (n r m : Nat) (rules : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rules k (UniformTemplate.round n r m rules s) =
      UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_round n r m rules k _

theorem iter_succ (n r m : Nat) (rules : List Rule) (j : Nat) (s : List Nat) :
    iter n r m rules (j + 1) s = UniformTemplate.round n r m rules (iter n r m rules j s) :=
  iter_round n r m rules j s

theorem notb {x : Bool} {P : Prop} (h : x = true ↔ P) : ((!x) = true ↔ ¬ P) := by
  cases x <;> simp_all

theorem andb {x y : Bool} {P Q : Prop} (h1 : x = true ↔ P) (h2 : y = true ↔ Q) :
    (x && y) = true ↔ P ∧ Q := by
  rw [Bool.and_eq_true, h1, h2]

theorem orb {x y : Bool} {P Q : Prop} (h1 : x = true ↔ P) (h2 : y = true ↔ Q) :
    (x || y) = true ↔ P ∨ Q := by
  rw [Bool.or_eq_true, h1, h2]

def TT : List Rule := [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2, Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12, Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19, Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.prev 41, Rule.not 24, Rule.ex 1 25, Rule.not 26, Rule.and 6 24, Rule.ex 1 28, Rule.not 29, Rule.and 2 30, Rule.ex 2 31, Rule.not 32, Rule.or 24 33, Rule.and 34 26, Rule.and 1 10, Rule.not 36, Rule.and 24 37, Rule.and 35 36, Rule.or 38 39, Rule.or 4 40]

theorem main (n m k : Nat) (hn : 1 ≤ n) (S : Nat → Bool)
    (h23 : ∀ t : Nat, t < n ^ 2 →
      Nat.testBit (getRel (iter n 2 m TT k (TT.map fun _ => 0)) 23) t = true)
    (h41 : ∀ t : Nat, t < n ^ 2 →
      (Nat.testBit (getRel (iter n 2 m TT k (TT.map fun _ => 0)) 41) t = true ↔
        S (dig n t 1) = true)) :
    ∀ t : Nat, t < n ^ 2 →
      (Nat.testBit (getRel (iter n 2 m TT (k + 1) (TT.map fun _ => 0)) 41) t = true ↔
        (dig n t 1 = 0 ∨ ((S (dig n t 1) = true ∨ ∀ u : Nat, u < dig n t 1 → S u = true) ∧
          ∃ u : Nat, u < n ∧ S u = false))) := by
  have hn0 : 0 < n := hn
  have hd : ∀ t a, dig n t a < n := fun t a => Nat.mod_lt _ hn0
  obtain ⟨s, hs⟩ : ∃ s, s = iter n 2 m TT k (TT.map fun _ => 0) := ⟨_, rfl⟩
  rw [← hs] at h23 h41
  rw [iter_succ, ← hs]
  obtain ⟨F, hF⟩ : ∃ F, F = UniformTemplate.round n 2 m TT s := ⟨_, rfl⟩
  rw [← hF]
  have P : ∀ j p rl, p = j + 1 → TT[j]? = some rl →
      getRel F p = evalRule n 2 m s (F.take j) rl := by
    intro j p rl hp h
    subst hp
    rw [hF]
    exact round_spec n 2 m TT s j rl h
  have S1 : ∀ t a v, t < n ^ 2 → 1 ≤ a → a ≤ 2 → v < n →
      setDig n t a v < n ^ 2 ∧ dig n (setDig n t a v) a = v ∧
      ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b :=
    fun t a v ht h1 h2 hv => setDig_spec hn0 ht h1 h2 hv
  have b1 : ∀ t, t < n ^ 2 → ((getRel F 1).testBit t = true ↔ True) := by
    intro t ht
    rw [P 0 1 (Rule.eq 1 1) rfl rfl]
    simp only [evalRule]
    rw [tb_maskOf]
    simp [ht]
  have b2 : ∀ t, t < n ^ 2 → ((getRel F 2).testBit t = true ↔ dig n t 2 < dig n t 1) := by
    intro t ht
    rw [P 1 2 (Rule.lt 2 1) rfl rfl]
    simp only [evalRule]
    rw [tb_maskOf]
    simp [ht]
  have b3 : ∀ t, t < n ^ 2 → ((getRel F 3).testBit t = true ↔ 0 < dig n t 1) := by
    intro t ht
    rw [P 2 3 (Rule.ex 2 2) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 2 v ht (by omega) le_rfl hv
      rw [b2 _ a1, a2, a3 1 le_rfl (by omega)] at h
      omega
    · intro h
      obtain ⟨a1, a2, a3⟩ := S1 t 2 0 ht (by omega) le_rfl hn0
      exact ⟨0, hn0, by rw [b2 _ a1, a2, a3 1 le_rfl (by omega)]; exact h⟩
  have b4 : ∀ t, t < n ^ 2 → ((getRel F 4).testBit t = true ↔ ¬ 0 < dig n t 1) := by
    intro t ht
    rw [P 3 4 (Rule.not 3) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b3 t ht)
  have b6 : ∀ t, t < n ^ 2 → ((getRel F 6).testBit t = true ↔ dig n t 1 = dig n t 2) := by
    intro t ht
    rw [P 5 6 (Rule.eq 1 2) rfl rfl]
    simp only [evalRule]
    rw [tb_maskOf]
    simp [ht]
  have b7 : ∀ t, t < n ^ 2 → ((getRel F 7).testBit t = true ↔ True) := by
    intro t ht
    rw [P 6 7 (Rule.prev 23) rfl rfl]
    simp only [evalRule]
    simp [h23 t ht]
  have b8 : ∀ t, t < n ^ 2 → ((getRel F 8).testBit t = true ↔ ¬ True) := by
    intro t ht
    rw [P 7 8 (Rule.not 7) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b7 t ht)
  have b9 : ∀ t, t < n ^ 2 → ((getRel F 9).testBit t = true ↔ False) := by
    intro t ht
    rw [P 8 9 (Rule.ex 1 8) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 1 v ht le_rfl (by omega) hv
      rw [b8 _ a1] at h
      exact h trivial
    · intro h; exact h.elim
  have b10 : ∀ t, t < n ^ 2 → ((getRel F 10).testBit t = true ↔ ¬ False) := by
    intro t ht
    rw [P 9 10 (Rule.not 9) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b9 t ht)
  have b24 : ∀ t, t < n ^ 2 → ((getRel F 24).testBit t = true ↔ S (dig n t 1) = true) := by
    intro t ht
    rw [P 23 24 (Rule.prev 41) rfl rfl]
    simp only [evalRule]
    exact h41 t ht
  have b25 : ∀ t, t < n ^ 2 → ((getRel F 25).testBit t = true ↔ ¬ S (dig n t 1) = true) := by
    intro t ht
    rw [P 24 25 (Rule.not 24) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b24 t ht)
  have b26 : ∀ t, t < n ^ 2 → ((getRel F 26).testBit t = true ↔ ∃ u, u < n ∧ ¬ S u = true) := by
    intro t ht
    rw [P 25 26 (Rule.ex 1 25) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 1 v ht le_rfl (by omega) hv
      rw [b25 _ a1, a2] at h
      exact ⟨v, hv, h⟩
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 1 v ht le_rfl (by omega) hv
      exact ⟨v, hv, by rw [b25 _ a1, a2]; exact h⟩
  have b28 : ∀ t, t < n ^ 2 →
      ((getRel F 28).testBit t = true ↔ dig n t 1 = dig n t 2 ∧ S (dig n t 1) = true) := by
    intro t ht
    rw [P 27 28 (Rule.and 6 24) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b6 t ht) (b24 t ht)
  have b29 : ∀ t, t < n ^ 2 → ((getRel F 29).testBit t = true ↔ S (dig n t 2) = true) := by
    intro t ht
    rw [P 28 29 (Rule.ex 1 28) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 1 v ht le_rfl (by omega) hv
      rw [b28 _ a1, a2, a3 2 (by omega) (by omega)] at h
      rw [← h.1]; exact h.2
    · intro h
      obtain ⟨a1, a2, a3⟩ := S1 t 1 (dig n t 2) ht le_rfl (by omega) (hd t 2)
      exact ⟨dig n t 2, hd t 2, by rw [b28 _ a1, a2, a3 2 (by omega) (by omega)]; exact ⟨rfl, h⟩⟩
  have b30 : ∀ t, t < n ^ 2 → ((getRel F 30).testBit t = true ↔ ¬ S (dig n t 2) = true) := by
    intro t ht
    rw [P 29 30 (Rule.not 29) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b29 t ht)
  have b31 : ∀ t, t < n ^ 2 →
      ((getRel F 31).testBit t = true ↔ dig n t 2 < dig n t 1 ∧ ¬ S (dig n t 2) = true) := by
    intro t ht
    rw [P 30 31 (Rule.and 2 30) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b2 t ht) (b30 t ht)
  have b32 : ∀ t, t < n ^ 2 →
      ((getRel F 32).testBit t = true ↔ ∃ w, w < dig n t 1 ∧ ¬ S w = true) := by
    intro t ht
    rw [P 31 32 (Rule.ex 2 31) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨a1, a2, a3⟩ := S1 t 2 v ht (by omega) le_rfl hv
      rw [b31 _ a1, a2, a3 1 le_rfl (by omega)] at h
      exact ⟨v, h.1, h.2⟩
    · rintro ⟨w, hw, h⟩
      have hwn : w < n := lt_trans hw (hd t 1)
      obtain ⟨a1, a2, a3⟩ := S1 t 2 w ht (by omega) le_rfl hwn
      exact ⟨w, hwn, by rw [b31 _ a1, a2, a3 1 le_rfl (by omega)]; exact ⟨hw, h⟩⟩
  have b33 : ∀ t, t < n ^ 2 →
      ((getRel F 33).testBit t = true ↔ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) := by
    intro t ht
    rw [P 32 33 (Rule.not 32) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b32 t ht)
  have b34 : ∀ t, t < n ^ 2 → ((getRel F 34).testBit t = true ↔
      S (dig n t 1) = true ∨ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) := by
    intro t ht
    rw [P 33 34 (Rule.or 24 33) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_or]
    exact orb (b24 t ht) (b33 t ht)
  have b35 : ∀ t, t < n ^ 2 → ((getRel F 35).testBit t = true ↔
      (S (dig n t 1) = true ∨ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) ∧
        ∃ u, u < n ∧ ¬ S u = true) := by
    intro t ht
    rw [P 34 35 (Rule.and 34 26) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b34 t ht) (b26 t ht)
  have b36 : ∀ t, t < n ^ 2 → ((getRel F 36).testBit t = true ↔ True ∧ ¬ False) := by
    intro t ht
    rw [P 35 36 (Rule.and 1 10) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b1 t ht) (b10 t ht)
  have b37 : ∀ t, t < n ^ 2 → ((getRel F 37).testBit t = true ↔ ¬ (True ∧ ¬ False)) := by
    intro t ht
    rw [P 36 37 (Rule.not 36) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    exact notb (b36 t ht)
  have b38 : ∀ t, t < n ^ 2 → ((getRel F 38).testBit t = true ↔
      S (dig n t 1) = true ∧ ¬ (True ∧ ¬ False)) := by
    intro t ht
    rw [P 37 38 (Rule.and 24 37) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b24 t ht) (b37 t ht)
  have b39 : ∀ t, t < n ^ 2 → ((getRel F 39).testBit t = true ↔
      ((S (dig n t 1) = true ∨ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) ∧
        ∃ u, u < n ∧ ¬ S u = true) ∧ (True ∧ ¬ False)) := by
    intro t ht
    rw [P 38 39 (Rule.and 35 36) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and]
    exact andb (b35 t ht) (b36 t ht)
  have b40 : ∀ t, t < n ^ 2 → ((getRel F 40).testBit t = true ↔
      (S (dig n t 1) = true ∧ ¬ (True ∧ ¬ False)) ∨
      (((S (dig n t 1) = true ∨ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) ∧
        ∃ u, u < n ∧ ¬ S u = true) ∧ (True ∧ ¬ False))) := by
    intro t ht
    rw [P 39 40 (Rule.or 38 39) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_or]
    exact orb (b38 t ht) (b39 t ht)
  have b41 : ∀ t, t < n ^ 2 → ((getRel F 41).testBit t = true ↔ ¬ 0 < dig n t 1 ∨
      ((S (dig n t 1) = true ∧ ¬ (True ∧ ¬ False)) ∨
      (((S (dig n t 1) = true ∨ ¬ ∃ w, w < dig n t 1 ∧ ¬ S w = true) ∧
        ∃ u, u < n ∧ ¬ S u = true) ∧ (True ∧ ¬ False)))) := by
    intro t ht
    rw [P 40 41 (Rule.or 4 40) rfl rfl]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_or]
    exact orb (b4 t ht) (b40 t ht)
  intro t ht
  rw [b41 t ht]
  constructor
  · rintro (h | (⟨_, h⟩ | ⟨⟨h1, ⟨u, hu, h2⟩⟩, _⟩))
    · left; omega
    · exact absurd ⟨trivial, not_false⟩ h
    · right
      refine ⟨?_, u, hu, by simpa using h2⟩
      rcases h1 with h1 | h1
      · left; exact h1
      · right
        intro w hw
        by_contra hc
        exact h1 ⟨w, hw, hc⟩
  · rintro (h | ⟨h1, u, hu, h2⟩)
    · left; omega
    · right; right
      refine ⟨⟨?_, u, hu, by simp [h2]⟩, trivial, not_false⟩
      rcases h1 with h1 | h1
      · left; exact h1
      · right
        rintro ⟨w, hw, hc⟩
        exact hc (h1 w hw)

end PEqualNP.Outside.L_lib_24831_aux

theorem PEqualNP.Outside.L_lib_24831 : ∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
  let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
  ∀ S : ℕ → Bool,
    (∀ t : ℕ, t < n ^ 2 → Nat.testBit (PEqualNP.UniformTemplate.getRel s0 23) t = true) →
    (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 41) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 41) t = true ↔
        (PEqualNP.UniformTemplate.dig n t 1 = 0 ∨ ((S (PEqualNP.UniformTemplate.dig n t 1) = true ∨ ∀ u : ℕ, u < PEqualNP.UniformTemplate.dig n t 1 → S u = true) ∧ ∃ u : ℕ, u < n ∧ S u = false))) := by
  intro n m k hn T s0 s1 S h23 h41
  exact PEqualNP.Outside.L_lib_24831_aux.main n m k hn S h23 h41
