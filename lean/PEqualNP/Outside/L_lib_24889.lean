import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24889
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

theorem not_maskOf (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, tb_maskOf, tb_maskOf, Nat.testBit_two_pow_sub_one]
  cases decide (t < N) <;> cases p t <;> rfl

def enc (n x y z : Nat) : Nat := x + n * (y + n * z)

theorem dig_enc1 {n x y z : Nat} (hx : x < n) : dig n (enc n x y z) 1 = x := by
  simp [dig, enc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_enc {n x y z : Nat} (hx : x < n) : enc n x y z / n = y + n * z := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem dig_enc2 {n x y z : Nat} (hx : x < n) (hy : y < n) : dig n (enc n x y z) 2 = y := by
  have : dig n (enc n x y z) 2 = (enc n x y z / n) % n := by simp [dig]
  rw [this, div_enc hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem dig_enc3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    dig n (enc n x y z) 3 = z := by
  have : dig n (enc n x y z) 3 = (enc n x y z / n / n) % n := by
    simp [dig, Nat.div_div_eq_div_mul, pow_two]
  rw [this, div_enc hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem setDig_enc2 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) :
    setDig n (enc n x y z) 2 v = enc n x v z := by
  unfold setDig
  rw [dig_enc2 hx hy]
  simp only [enc, show 2 - 1 = 1 from rfl, pow_one]
  have h1 : x + n * (y + n * z) = (x + n * n * z) + y * n := by ring
  have h2 : x + n * (v + n * z) = (x + n * n * z) + v * n := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem setDig_enc3 {n x y z : Nat} (v : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    setDig n (enc n x y z) 3 v = enc n x y v := by
  unfold setDig
  rw [dig_enc3 hx hy hz]
  simp only [enc, show 3 - 1 = 2 from rfl]
  have h1 : x + n * (y + n * z) = (x + n * y) + z * n ^ 2 := by ring
  have h2 : x + n * (y + n * v) = (x + n * y) + v * n ^ 2 := by ring
  rw [h1, h2, Nat.add_sub_cancel]

theorem enc_lt {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : enc n x y z < n ^ 3 := by
  unfold enc
  have h1 : y + n * z ≤ n - 1 + n * (n - 1) := by
    have := Nat.mul_le_mul_left n (show z ≤ n - 1 by omega); omega
  have h2 : x + n * (y + n * z) ≤ n - 1 + n * (n - 1 + n * (n - 1)) := by
    have := Nat.mul_le_mul_left n h1; omega
  have h3 : n - 1 + n * (n - 1 + n * (n - 1)) + 1 = n ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  omega

theorem enc_of_lt {n t : Nat} (ht : t < n ^ 3) :
    ∃ x y z, x < n ∧ y < n ∧ z < n ∧ t = enc n x y z := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  refine ⟨t % n, t / n % n, t / n / n, Nat.mod_lt _ hn, Nat.mod_lt _ hn, ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 3 := ht
      _ = _ := by ring
  · unfold enc
    have e1 := Nat.mod_add_div t n
    have e2 := Nat.mod_add_div (t / n) n
    rw [e2]; exact e1.symm


theorem setDig_enc1 {n x y z : Nat} (v : Nat) (hx : x < n) :
    setDig n (enc n x y z) 1 v = enc n v y z := by
  unfold setDig
  rw [dig_enc1 hx]
  simp only [enc, show 1 - 1 = 0 from rfl, pow_zero, Nat.mul_one]
  omega

theorem prev_and (n : Nat) (B : Nat) (p : Nat → Bool)
    (h : ∀ t, t < n ^ 3 → (B.testBit t = true ↔ p (dig n t 1) = true)) :
    B &&& maskOf (n ^ 3) (fun t => dig n t 1 == dig n t 2)
      = maskOf (n ^ 3) (fun t => p (dig n t 1) && (dig n t 1 == dig n t 2)) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, tb_maskOf, tb_maskOf]
  by_cases ht : t < n ^ 3
  · have h1 : B.testBit t = p (dig n t 1) := Bool.eq_iff_iff.mpr (h t ht)
    simp [ht, h1]
  · simp [ht]

theorem ex1 (n : Nat) (p : Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => p (dig n s 1) && (dig n s 1 == dig n s 2))).testBit
        (setDig n t 1 v))
    = maskOf (n ^ 3) (fun t => p (dig n t 2)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc1 v hx, tb_maskOf, dig_enc1 hv, dig_enc2 hv hy] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨-, h1, rfl⟩ := h
    exact h1
  · intro h
    refine ⟨y, hy, ?_⟩
    rw [setDig_enc1 y hx, tb_maskOf, dig_enc1 hy, dig_enc2 hy hy]
    simp [enc_lt hy hy hz, h]

theorem ex3 (n : Nat) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => decide (dig n s 3 < dig n s 1) && decide (dig n s 2 < dig n s 3))).testBit
        (setDig n t 3 v))
    = maskOf (n ^ 3) (fun t => decide (dig n t 2 + 1 < dig n t 1)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx, dig_enc2 hx hy]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc3 v hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [decide_eq_true_eq]
    omega
  · intro h
    simp only [decide_eq_true_eq] at h
    have hv : y + 1 < n := by omega
    refine ⟨y + 1, hv, ?_⟩
    rw [setDig_enc3 (y + 1) hx hy hz, tb_maskOf, dig_enc1 hx, dig_enc2 hx hy, dig_enc3 hx hy hv]
    simp [enc_lt hx hy hv, h]

theorem ex2 (n : Nat) (p : Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v =>
      (maskOf (n ^ 3) (fun s => p (dig n s 2) &&
        (decide (dig n s 2 < dig n s 1) && !decide (dig n s 2 + 1 < dig n s 1)))).testBit
        (setDig n t 2 v))
    = maskOf (n ^ 3) (fun t => decide (1 ≤ dig n t 1) && p (dig n t 1 - 1)) := by
  apply maskOf_ext; intro t ht
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := enc_of_lt ht
  rw [dig_enc1 hx]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [setDig_enc2 v hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    obtain ⟨-, h1, h2, h3⟩ := h
    have e : v = x - 1 := by omega
    subst e
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, h1⟩
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hv : x - 1 < n := by omega
    refine ⟨x - 1, hv, ?_⟩
    rw [setDig_enc2 (x - 1) hx hy, tb_maskOf, dig_enc1 hx, dig_enc2 hx hv]
    have h4 : ¬ (x - 1 + 1 < x) := by omega
    have h5 : x - 1 < x := by omega
    simp [enc_lt hx hv hz, h.2, h4, h5]

end PEqualNP.Outside.L_lib_24889

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24889

theorem PEqualNP.Outside.L_lib_24889 : (∀ (n m : ℕ) (prv : List ℕ) (p : ℕ → Bool), 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.ex 1 3, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 5 6, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 3 7, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.and 8 10, PEqualNP.UniformTemplate.Rule.and 4 11, PEqualNP.UniformTemplate.Rule.ex 2 12]
  let c : List ℕ := PEqualNP.UniformTemplate.round n 3 m T prv
  (∀ t : ℕ, t < n ^ 3 → (Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = true ↔ p (PEqualNP.UniformTemplate.dig n t 1) = true)) →
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel c 13) t = true ↔ (1 ≤ PEqualNP.UniformTemplate.dig n t 1 ∧ p (PEqualNP.UniformTemplate.dig n t 1 - 1) = true))) := by
  intro n m prv p _hn T c hP t ht
  have hc : getRel c 13 = maskOf (n ^ 3) (fun t => decide (1 ≤ dig n t 1) && p (dig n t 1 - 1)) := by
    have hW3 := prev_and n (getRel prv 1) p hP
    simp only [c, T, UniformTemplate.round, List.foldl_cons, List.foldl_nil, List.nil_append,
      List.cons_append, evalRule]
    simp only [getRel, List.getD_cons_succ, List.getD_cons_zero, Nat.add_one_sub_one] at hW3 ⊢
    simp only [hW3, and_maskOf, not_maskOf, ex1, ex3, ex2]
  rw [hc, tb_maskOf]
  simp [ht]
