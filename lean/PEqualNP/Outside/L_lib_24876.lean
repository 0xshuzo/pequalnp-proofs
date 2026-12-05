import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24876

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

def T : List Rule := [Rule.lt 3 1, Rule.eq 1 3, Rule.lt 4 2, Rule.and 2 3, Rule.or 1 4]

theorem round_indep (n m : ℕ) (p q : List ℕ) :
    PEqualNP.UniformTemplate.round n 4 m T p = PEqualNP.UniformTemplate.round n 4 m T q := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule]

theorem iter_eq (n m k : ℕ) (hk : 1 ≤ k) (s : List ℕ) :
    iter n 4 m T k s = PEqualNP.UniformTemplate.round n 4 m T [] := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [iter]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; rw [iter]; exact round_indep n m s []
    · rw [ih hpos]

theorem rel5 (n m : ℕ) : getRel (PEqualNP.UniformTemplate.round n 4 m T []) 5 =
    maskOf (n ^ 4) (fun t => decide (dig n t 3 < dig n t 1)) |||
    (maskOf (n ^ 4) (fun t => dig n t 1 == dig n t 3) &&&
      maskOf (n ^ 4) (fun t => decide (dig n t 4 < dig n t 2))) := by
  simp [PEqualNP.UniformTemplate.round, T, evalRule, getRel]

theorem lex (n a b c e : ℕ) (hb : b < n) (he : e < n) :
    a * n + b < c * n + e ↔ a < c ∨ (a = c ∧ b < e) := by
  constructor
  · intro h
    rcases lt_trichotomy a c with hac | hac | hac
    · exact Or.inl hac
    · subst hac; right; exact ⟨rfl, by omega⟩
    · exfalso
      have : (c + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hac
      nlinarith
  · rintro (hac | ⟨rfl, hbe⟩)
    · have : (a + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hac
      nlinarith
    · omega

end PEqualNP.Outside.L_lib_24876

theorem PEqualNP.Outside.L_lib_24876 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 4 2, PEqualNP.UniformTemplate.Rule.and 2 3, PEqualNP.UniformTemplate.Rule.or 1 4]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 4 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 4 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 5) t = true ↔ (n - 1 - PEqualNP.UniformTemplate.dig n t 1) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 2) < (n - 1 - PEqualNP.UniformTemplate.dig n t 3) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 4))
  ) := by
  intro n m k hn hk T' s t ht
  show (Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 4 m PEqualNP.Outside.L_lib_24876.T k
    (PEqualNP.Outside.L_lib_24876.T.map fun _ => 0)) 5) t = true ↔ _)
  rw [PEqualNP.Outside.L_lib_24876.iter_eq n m k hk, PEqualNP.Outside.L_lib_24876.rel5]
  have h1 := Nat.mod_lt (t / n ^ (1 - 1)) (show 0 < n by omega)
  have h2 := Nat.mod_lt (t / n ^ (2 - 1)) (show 0 < n by omega)
  have h3 := Nat.mod_lt (t / n ^ (3 - 1)) (show 0 < n by omega)
  have h4 := Nat.mod_lt (t / n ^ (4 - 1)) (show 0 < n by omega)
  simp only [Nat.testBit_or, Nat.testBit_and, PEqualNP.Outside.L_lib_24876.testBit_maskOf, ht,
    decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [PEqualNP.Outside.L_lib_24876.lex n _ _ _ _ (by omega) (by omega)]
  unfold PEqualNP.UniformTemplate.dig
  omega
