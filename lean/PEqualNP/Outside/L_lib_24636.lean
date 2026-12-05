import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24636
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
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

theorem maskOf_ext {N : Nat} {p q : Nat → Bool} (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf, tb_maskOf]
  by_cases ht : t < N
  · simp [ht, h t ht]
  · simp [ht]

theorem and_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem or_maskOf (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, tb_maskOf, tb_maskOf, tb_maskOf]
  cases decide (t < N) <;> cases p t <;> cases q t <;> rfl

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

theorem maskOf_false (N : Nat) : maskOf N (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [tb_maskOf]; simp

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    maskOf N p = 2 ^ N - 1 ↔ ∀ t, t < N → p t = true := by
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [tb_maskOf, Nat.testBit_two_pow_sub_one, ht, decide_true, Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq; intro t
    rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

theorem dig1 {n x y : Nat} (hx : x < n) : dig n (x + n * y) 1 = x := by
  simp [dig, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem dig2 {n x y : Nat} (hx : x < n) (hy : y < n) : dig n (x + n * y) 2 = y := by
  have hn : 0 < n := by omega
  have : (x + n * y) / n = y := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx]; simp
  simp [dig, this, Nat.mod_eq_of_lt hy]

theorem set1 {n x y : Nat} (v : Nat) (hx : x < n) : setDig n (x + n * y) 1 v = v + n * y := by
  unfold setDig; rw [dig1 hx]; simp; omega

theorem set2 {n x y : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (x + n * y) 2 v = x + n * v := by
  unfold setDig; rw [dig2 hx hy]; simp
  have : y * n ≤ x + n * y := by nlinarith
  rw [Nat.mul_comm v n, Nat.mul_comm y n] at *
  omega

theorem enc_lt {n x y : Nat} (hx : x < n) (hy : y < n) : x + n * y < n ^ 2 := by
  have : n * y + x < n * y + n := by omega
  have : n * y + n = n * (y + 1) := by ring
  have : n * (y + 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  rw [pow_two]; omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 2) :
    ∃ x y, x < n ∧ y < n ∧ t = x + n * y := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n, Nat.mod_lt _ hn, ?_, (Nat.mod_add_div t n).symm⟩
  rw [Nat.div_lt_iff_lt_mul hn]; rw [pow_two] at ht; exact ht

theorem ex2 (n : Nat) (Q : Nat → Nat → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => Q (dig n s 1) (dig n s 2))).testBit (setDig n t 2 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun v => Q (dig n t 1) v) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, hx, hy, rfl⟩ := enc_of_lt ht
  rw [dig1 hx]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [set2 v hx hy, tb_maskOf, dig1 hx, dig2 hx hv] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [set2 v hx hy, tb_maskOf, dig1 hx, dig2 hx hv]
    simp [enc_lt hx hv, h]

theorem ex1 (n : Nat) (Q : Nat → Nat → Bool) :
    maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => Q (dig n s 1) (dig n s 2))).testBit (setDig n t 1 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun v => Q v (dig n t 2)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, hx, hy, rfl⟩ := enc_of_lt ht
  rw [dig2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [set1 v hx, tb_maskOf, dig1 hv, dig2 hv hy] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨v, hv, h.2⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨v, hv, ?_⟩
    rw [set1 v hx, tb_maskOf, dig1 hv, dig2 hv hy]
    simp [enc_lt hv hy, h]

def rules : List Rule :=
  [Rule.lt 2 1, Rule.ex 2 1, Rule.not 2, Rule.prev 16, Rule.eq 1 2, Rule.and 5 4, Rule.ex 1 6,
   Rule.not 7, Rule.and 1 8, Rule.ex 2 9, Rule.not 10, Rule.not 4, Rule.ex 1 12, Rule.or 4 11,
   Rule.and 14 13, Rule.or 3 15]

theorem rules_length : rules.length = 16 := rfl

theorem rules_wf : WellFormed 2 true rules = true := by decide

def newD (n : Nat) (P : Nat → Bool) (x : Nat) : Bool :=
  !((List.range n).any fun v => decide (v < x)) ||
    ((P x || !((List.range n).any fun u => decide (u < x) && !((List.range n).any fun v => (v == u) && P v)))
      && (List.range n).any fun v => !P v)

theorem e2 (n : Nat) : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => decide (dig n s 2 < dig n s 1))).testBit (setDig n t 2 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun v => decide (v < dig n t 1)) :=
  ex2 n (fun x y => decide (y < x))

theorem e7 (n : Nat) (P : Nat → Bool) : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => (dig n s 1 == dig n s 2) && P (dig n s 1))).testBit (setDig n t 1 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun v => (v == dig n t 2) && P v) :=
  ex1 n (fun x y => (x == y) && P x)

theorem e10 (n : Nat) (P : Nat → Bool) : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => decide (dig n s 2 < dig n s 1) &&
        !((List.range n).any fun w => (w == dig n s 2) && P w))).testBit (setDig n t 2 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun u =>
        decide (u < dig n t 1) && !((List.range n).any fun w => (w == u) && P w)) :=
  ex2 n (fun x y => decide (y < x) && !((List.range n).any fun w => (w == y) && P w))

theorem e13 (n : Nat) (P : Nat → Bool) : maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 2) (fun s => !P (dig n s 1))).testBit (setDig n t 1 v))
    = maskOf (n ^ 2) (fun t => (List.range n).any fun v => !P v) :=
  ex1 n (fun x _ => !P x)

theorem round16 (n m : Nat) (prv : List Nat) (P : Nat → Bool)
    (h : getRel prv 16 = maskOf (n ^ 2) (fun t => P (dig n t 1))) :
    getRel (PEqualNP.UniformTemplate.round n 2 m rules prv) 16 =
      maskOf (n ^ 2) (fun t => newD n P (dig n t 1)) := by
  unfold PEqualNP.UniformTemplate.round rules
  simp only [getRel] at h
  simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
  simp only [evalRule, getRel, h, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one]
  simp only [and_maskOf, or_maskOf, not_maskOf, e2, e7, e10, e13, newD]

theorem newD_init (n x : Nat) (hn : 1 ≤ n) (hx : x < n) :
    newD n (fun _ => false) x = decide (x ≤ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [newD, Bool.and_false, Bool.or_false, Bool.not_false, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_true, List.any_eq_false, List.mem_range, decide_eq_true_eq,
    Bool.and_true, Bool.false_or]
  constructor
  · rintro (h | ⟨h, _⟩)
    · by_contra hc; exact h 0 (by omega) (by omega)
    · by_contra hc; have := h 0 (by omega); simp at this; omega
  · intro h
    left; intro v _ hv; omega

theorem newD_step (n j x : Nat) (hj : j < n) (hx : x < n) :
    newD n (fun y => decide (y ≤ j)) x = decide (x ≤ (if j + 1 < n then j + 1 else 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [newD, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.any_eq_false, List.mem_range, decide_eq_true_eq]
  by_cases hjn : j + 1 < n
  · rw [if_pos hjn]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · by_contra hc; exact absurd (h 0 (by omega)) (by omega)
      · rcases h1 with h1 | h1
        · omega
        · by_contra hc
          have := h1 (j + 1) (by omega)
          simp at this
          omega
    · intro h
      right
      refine ⟨?_, ⟨n - 1, by omega, by simp; omega⟩⟩
      by_cases hxj : x ≤ j
      · left; simpa using hxj
      · right
        intro u hu hux
        exact hux.2 u hu ⟨by simp, by omega⟩
  · rw [if_neg hjn]
    constructor
    · rintro (h | ⟨_, ⟨v, hv, hpv⟩⟩)
      · by_contra hc; exact absurd (h 0 (by omega)) (by omega)
      · simp at hpv; omega
    · intro h
      left; intro v _ hv; omega

theorem iter_succ' (n r m : Nat) (rl : List Rule) : ∀ k (s : List Nat),
    iter n r m rl (k + 1) s = PEqualNP.UniformTemplate.round n r m rl (iter n r m rl k s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [iter, ih (PEqualNP.UniformTemplate.round n r m rl s)]; rfl

theorem dig1_lt (n t : Nat) (hn : 1 ≤ n) : dig n t 1 < n := Nat.mod_lt _ (by omega)

theorem mod_step (n k : Nat) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (if (k - 1) % n + 1 < n then (k - 1) % n + 1 else 0) = k % n := by
  have hk' : k = (k - 1) + 1 := by omega
  have h1 := Nat.mod_lt (k - 1) (by omega : 0 < n)
  conv_rhs => rw [hk']
  rw [Nat.add_mod]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h]
  · have he : (k - 1) % n + 1 = n := by omega
    rcases Nat.lt_or_ge 1 n with h2 | h2
    · rw [Nat.mod_eq_of_lt h2, he, Nat.mod_self]
    · have : n = 1 := by omega
      subst this; rw [Nat.mod_one]

theorem start16 (n : Nat) :
    getRel (rules.map fun _ => (0 : Nat)) 16 = maskOf (n ^ 2) (fun t => (fun _ => false) (dig n t 1)) := by
  rw [maskOf_false]; rfl

theorem main (n m : Nat) (hn : 1 ≤ n) : ∀ k, 1 ≤ k →
    getRel (iter n 2 m rules k (rules.map fun _ => 0)) 16 =
      maskOf (n ^ 2) (fun t => decide (dig n t 1 ≤ (k - 1) % n)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [iter_succ']
    show getRel (PEqualNP.UniformTemplate.round n 2 m rules (rules.map fun _ => 0)) 16 = _
    rw [round16 n m _ (fun _ => false) (start16 n)]
    apply maskOf_ext; intro t _
    rw [newD_init n _ hn (dig1_lt n t hn)]
    simp
  | succ k hk ih =>
    rw [iter_succ', round16 n m _ (fun y => decide (y ≤ (k - 1) % n)) ih]
    apply maskOf_ext; intro t _
    rw [newD_step n ((k - 1) % n) _ (Nat.mod_lt _ (by omega)) (dig1_lt n t hn), mod_step n k hn hk]
    simp

end PEqualNP.Outside.L_lib_24636

theorem PEqualNP.Outside.L_lib_24636 : (
  ∃ K : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 2 true K = true ∧ K.length ≤ 24 ∧
    ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 2 m K k (K.map fun _ => 0)) K.length =
        PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => decide (PEqualNP.UniformTemplate.dig n t 1 ≤ (k - 1) % n))
  ) := by
  refine ⟨PEqualNP.Outside.L_lib_24636.rules, PEqualNP.Outside.L_lib_24636.rules_wf, by decide,
    fun n m k hn hk => ?_⟩
  rw [PEqualNP.Outside.L_lib_24636.rules_length]
  exact PEqualNP.Outside.L_lib_24636.main n m hn k hk

