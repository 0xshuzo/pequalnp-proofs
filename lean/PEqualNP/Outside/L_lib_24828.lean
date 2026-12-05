import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24828_aux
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

def T41 : List Rule := [Rule.eq 1 1, Rule.lt 2 1, Rule.ex 2 2, Rule.not 3, Rule.prev 1, Rule.eq 1 2, Rule.prev 23, Rule.not 7, Rule.ex 1 8, Rule.not 9, Rule.and 6 7, Rule.ex 1 11, Rule.not 12, Rule.and 2 13, Rule.ex 2 14, Rule.not 15, Rule.or 7 16, Rule.and 17 9, Rule.not 1, Rule.and 7 19, Rule.and 18 1, Rule.or 20 21, Rule.or 4 22, Rule.prev 41, Rule.not 24, Rule.ex 1 25, Rule.not 26, Rule.and 6 24, Rule.ex 1 28, Rule.not 29, Rule.and 2 30, Rule.ex 2 31, Rule.not 32, Rule.or 24 33, Rule.and 34 26, Rule.and 1 10, Rule.not 36, Rule.and 24 37, Rule.and 35 36, Rule.or 38 39, Rule.or 4 40]

theorem core (n m : Nat) (hn : 1 ≤ n) (s0 : List Nat) (S : Nat → Bool)
    (hS : ∀ t : Nat, t < n ^ 2 → (Nat.testBit (getRel s0 23) t = true ↔ S (dig n t 1) = true))
    (hex : ∃ u : Nat, u < n ∧ S u = false) (t : Nat) (ht : t < n ^ 2) :
    (Nat.testBit (getRel (UniformTemplate.round n 2 m T41 s0) 41) t = true ↔
      (dig n t 1 = 0 ∨ Nat.testBit (getRel s0 41) t = true)) := by
  have hn0 : 0 < n := hn
  obtain ⟨F, hF⟩ : ∃ F, F = UniformTemplate.round n 2 m T41 s0 := ⟨_, rfl⟩
  rw [← hF]
  have R : ∀ p rl, T41[p - 1]? = some rl → 1 ≤ p →
      getRel F p = evalRule n 2 m s0 (F.take (p - 1)) rl := by
    intro p rl h hp
    have := round_spec n 2 m T41 s0 (p - 1) rl h
    rw [show p - 1 + 1 = p by omega, ← hF] at this
    exact this
  have b2 : ∀ u, u < n ^ 2 → (getRel F 2).testBit u = decide (dig n u 2 < dig n u 1) := by
    intro u hu
    rw [R 2 (Rule.lt 2 1) rfl (by omega)]
    simp only [evalRule]
    rw [tb_maskOf]
    simp [hu]
  have b3 : (getRel F 3).testBit t = true ↔ 0 < dig n t 1 := by
    rw [R 3 (Rule.ex 2 2) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨h1, h2, h3⟩ := setDig_spec (r := 2) (a := 2) hn0 ht (by omega) le_rfl hv
      rw [b2 _ h1, h2, h3 1 le_rfl (by omega)] at h
      have := of_decide_eq_true h
      omega
    · intro h
      obtain ⟨h1, h2, h3⟩ := setDig_spec (r := 2) (a := 2) (v := 0) hn0 ht (by omega) le_rfl hn0
      refine ⟨0, hn0, ?_⟩
      rw [b2 _ h1, h2, h3 1 le_rfl (by omega)]
      exact decide_eq_true h
  have b4 : (getRel F 4).testBit t = true ↔ dig n t 1 = 0 := by
    rw [R 4 (Rule.not 3) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht]
    constructor
    · intro h
      by_contra hc
      rw [b3.2 (by omega)] at h
      simp at h
    · intro h
      cases hb : (getRel F 3).testBit t with
      | false => rfl
      | true => exact absurd (b3.1 hb) (by omega)
  have e7 : getRel F 7 = getRel s0 23 := by
    rw [R 7 (Rule.prev 23) rfl (by omega)]
    simp only [evalRule]
  have b8 : ∀ u, u < n ^ 2 → (getRel F 8).testBit u = !(S (dig n u 1)) := by
    intro u hu
    rw [R 8 (Rule.not 7) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ hu, e7, Bool.eq_iff_iff.2 (hS u hu)]
  have b9 : (getRel F 9).testBit t = true := by
    rw [R 9 (Rule.ex 1 8) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bex _ _ ht]
    obtain ⟨u0, hu0, hSu⟩ := hex
    obtain ⟨h1, h2, _⟩ := setDig_spec (r := 2) (a := 1) hn0 ht le_rfl (by omega) hu0
    exact ⟨u0, hu0, by rw [b8 _ h1, h2, hSu]; rfl⟩
  have b10 : (getRel F 10).testBit t = false := by
    rw [R 10 (Rule.not 9) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht, b9]
    rfl
  have b36 : (getRel F 36).testBit t = false := by
    rw [R 36 (Rule.and 1 10) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and, b10, Bool.and_false]
  have b37 : (getRel F 37).testBit t = true := by
    rw [R 37 (Rule.not 36) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [bnot _ ht, b36]
    rfl
  have b38 : (getRel F 38).testBit t = (getRel F 24).testBit t := by
    rw [R 38 (Rule.and 24 37) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and, b37, Bool.and_true]
  have b39 : (getRel F 39).testBit t = false := by
    rw [R 39 (Rule.and 35 36) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_and, b36, Bool.and_false]
  have b40 : (getRel F 40).testBit t = (getRel F 24).testBit t := by
    rw [R 40 (Rule.or 38 39) rfl (by omega)]
    simp (disch := omega) only [evalRule, getRel_take]
    rw [Nat.testBit_or, b38, b39, Bool.or_false]
  have e24 : getRel F 24 = getRel s0 41 := by
    rw [R 24 (Rule.prev 41) rfl (by omega)]
    simp only [evalRule]
  rw [R 41 (Rule.or 4 40) rfl (by omega)]
  simp (disch := omega) only [evalRule, getRel_take]
  rw [Nat.testBit_or, Bool.or_eq_true, b40, e24, b4]

end PEqualNP.Outside.L_lib_24828_aux

theorem PEqualNP.Outside.L_lib_24828 : ∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.prev 23, PEqualNP.UniformTemplate.Rule.not 7, PEqualNP.UniformTemplate.Rule.ex 1 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 6 7, PEqualNP.UniformTemplate.Rule.ex 1 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 2 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.or 7 16, PEqualNP.UniformTemplate.Rule.and 17 9, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 7 19, PEqualNP.UniformTemplate.Rule.and 18 1, PEqualNP.UniformTemplate.Rule.or 20 21, PEqualNP.UniformTemplate.Rule.or 4 22, PEqualNP.UniformTemplate.Rule.prev 41, PEqualNP.UniformTemplate.Rule.not 24, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.not 26, PEqualNP.UniformTemplate.Rule.and 6 24, PEqualNP.UniformTemplate.Rule.ex 1 28, PEqualNP.UniformTemplate.Rule.not 29, PEqualNP.UniformTemplate.Rule.and 2 30, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.or 24 33, PEqualNP.UniformTemplate.Rule.and 34 26, PEqualNP.UniformTemplate.Rule.and 1 10, PEqualNP.UniformTemplate.Rule.not 36, PEqualNP.UniformTemplate.Rule.and 24 37, PEqualNP.UniformTemplate.Rule.and 35 36, PEqualNP.UniformTemplate.Rule.or 38 39, PEqualNP.UniformTemplate.Rule.or 4 40]
  let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T (k + 1) (T.map fun _ => 0)
  ∀ S : ℕ → Bool,
    (∀ t : ℕ, t < n ^ 2 → (Nat.testBit (PEqualNP.UniformTemplate.getRel s0 23) t = true ↔ S (PEqualNP.UniformTemplate.dig n t 1) = true)) →
    (∃ u : ℕ, u < n ∧ S u = false) →
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 41) t = true ↔ (PEqualNP.UniformTemplate.dig n t 1 = 0 ∨ Nat.testBit (PEqualNP.UniformTemplate.getRel s0 41) t = true)) := by
  intro n m k hn T s0 s1 S hS hex t ht
  have e : s1 = PEqualNP.UniformTemplate.round n 2 m T s0 :=
    PEqualNP.Outside.L_lib_24828_aux.iter_round n 2 m T k (T.map fun _ => 0)
  rw [e]
  exact PEqualNP.Outside.L_lib_24828_aux.core n m hn s0 S hS hex t ht
