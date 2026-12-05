import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25096

open PEqualNP.UniformTemplate

def program : List Rule :=
  [.lt 2 1, .lt 1 3, .and 1 2, .ex 1 3,
   .lt 3 2, .and 5 1, .ex 2 6, .and 4 7,
   .E 1 2, .and 8 9, .not 10]

private def lessMask (n a b : ℕ) : ℕ :=
  maskOf (n ^ 3) fun t => decide (dig n t a < dig n t b)

private def existsMask (n a rel : ℕ) : ℕ :=
  maskOf (n ^ 3) fun t => (List.range n).any fun v => rel.testBit (setDig n t a v)

private def bad (n m : ℕ) : ℕ :=
  (existsMask n 1 (lessMask n 2 1 &&& lessMask n 1 3) &&&
   existsMask n 2 (lessMask n 3 2 &&& lessMask n 2 1)) &&&
   maskOf (n ^ 3) fun t => adj m (dig n t 1) (dig n t 2)

private theorem settled (n m k : ℕ) (s : List ℕ) :
    getRel (iter n 3 m program (k + 1) s) program.length =
      (2 ^ (n ^ 3) - 1) ^^^ bad n m := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (UniformTemplate.round n 3 m program s)

private theorem mask_bit (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    have step : maskOf (N + 1) p =
        if p N then maskOf N p ||| (1 <<< N) else maskOf N p := by
      simp [maskOf, List.range_succ, List.foldl_append]
    rw [step]
    by_cases ht : N = t
    · subst t
      cases hp : p N <;> simp [hp, Nat.one_shiftLeft, ih]
    · have hlt : t < N + 1 ↔ t < N := by omega
      cases p N <;> simp [Nat.one_shiftLeft, ht, ih, hlt]

private def tuple {n : ℕ} (x y z : Fin n) : ℕ := x.val + n * (y.val + n * z.val)

private theorem peel {n : ℕ} (x : Fin n) (r : ℕ) : (x.val + n * r) / n = r := by
  simp [Nat.add_mul_div_left _ _ x.pos, Nat.div_eq_of_lt x.isLt]

private theorem tuple_lt {n : ℕ} (x y z : Fin n) : tuple x y z < n ^ 3 := by
  rw [show n ^ 3 = n * n * n by simp [pow_succ],
    ← Nat.div_lt_iff_lt_mul x.pos, ← Nat.div_lt_iff_lt_mul x.pos]
  simpa only [tuple, peel] using z.isLt

private theorem tuple_of_lt {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, tuple x y z = t := by
  have hz : t / n / n < n := by
    simpa [Nat.div_lt_iff_lt_mul hn, pow_succ] using ht
  exact ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨t / n % n, Nat.mod_lt _ hn⟩,
    ⟨t / n / n, hz⟩, by simp only [tuple, Nat.mod_add_div]⟩

private theorem digit_one {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 1 = x.val := by
  simp [dig, tuple, Nat.mod_eq_of_lt x.isLt]

private theorem digit_two {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 2 = y.val := by
  simp [dig, tuple, peel, Nat.mod_eq_of_lt y.isLt]

private theorem digit_three {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 3 = z.val := by
  simp [dig, tuple, pow_two, ← Nat.div_div_eq_div_mul, peel, Nat.mod_eq_of_lt z.isLt]

private theorem set_one {n : ℕ} (x y z i : Fin n) :
    setDig n (tuple x y z) 1 i = tuple i y z := by
  simp only [setDig, digit_one, Nat.reduceSub, pow_zero, Nat.mul_one]
  simp [tuple, Nat.add_comm]

private theorem set_two {n : ℕ} (x y z i : Fin n) :
    setDig n (tuple x y z) 2 i = tuple x i z := by
  simp only [setDig, digit_two, Nat.reduceSub, pow_one]
  simp only [tuple, Nat.mul_add, Nat.mul_comm n y.val, Nat.mul_comm n i.val]
  omega

private theorem exists_bit {n : ℕ} (x y z : Fin n) (a rel : ℕ) :
    (existsMask n a rel).testBit (tuple x y z) = true ↔
      ∃ i : Fin n, rel.testBit (setDig n (tuple x y z) a i) = true := by
  simp only [existsMask, mask_bit, tuple_lt, true_and, List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩⟩

private theorem between {n : ℕ} (a b : Fin n) :
    (∃ i : Fin n, a.val < i.val ∧ i.val < b.val) ↔ a.val + 2 ≤ b.val := by
  constructor
  · rintro ⟨i, hi, hj⟩
    omega
  · intro h
    have hb := b.isLt
    exact ⟨⟨a.val + 1, by omega⟩, Nat.lt_succ_self _, by change a.val + 1 < b.val; omega⟩

private theorem bad_bit {n m : ℕ} (u v w : Fin n) :
    (bad n m).testBit (tuple u v w) = true ↔
      (v.val + 2 ≤ w.val ∧ w.val + 2 ≤ u.val) ∧ adj m u v = true := by
  simp only [bad, Nat.testBit_and, Bool.and_eq_true_iff, exists_bit, set_one, set_two,
    lessMask, mask_bit, tuple_lt, true_and, decide_eq_true_eq, digit_one, digit_two,
    digit_three, between]

private theorem bad_zero {n m : ℕ} (hn : 0 < n) : bad n m = 0 ↔
    ∀ u v : ℕ, u < n → v < n → adj m u v = true → u ≤ v + 3 := by
  constructor
  · intro h u v hu hv he
    by_contra hfar
    let w : Fin n := ⟨v + 2, by omega⟩
    have hb := (bad_bit (m := m) ⟨u, hu⟩ ⟨v, hv⟩ w).2
      ⟨⟨le_rfl, by change v + 2 + 2 ≤ u; omega⟩, he⟩
    simp [h] at hb
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero hne
    have bound : t < n ^ 3 := by
      simp only [bad, Nat.testBit_and, Bool.and_eq_true_iff, mask_bit] at ht
      exact ht.2.1
    obtain ⟨u, v, w, rfl⟩ := tuple_of_lt hn bound
    obtain ⟨⟨hw, hu⟩, he⟩ := (bad_bit u v w).1 ht
    have := h u v u.isLt v.isLt he
    omega

private theorem xor_unchanged (a b : ℕ) : a ^^^ b = a ↔ b = 0 := by
  constructor
  · intro h
    simpa [← Nat.xor_assoc] using congrArg (fun r => a ^^^ r) h
  · rintro rfl
    exact Nat.xor_zero a

end PEqualNP.Outside.L_lib_25096

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25096 in
theorem PEqualNP.Outside.L_lib_25096 : (∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 3 true rules = true ∧ rules.length ≤ 16 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∀ k : ℕ, rules.length * n ^ 3 ≤ k →
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 3 m rules k (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ 3) - 1) = PEqualNP.UniformTemplate.answer n 3 m rules) ∧
    (PEqualNP.UniformTemplate.answer n 3 m rules = true ↔
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → u ≤ v + 3))) := by
  refine ⟨program, by decide +kernel, by decide +kernel, ?_⟩
  intro n m hn
  have clock : 0 < program.length * n ^ 3 :=
    Nat.mul_pos (by decide +kernel) (Nat.pow_pos hn)
  have last (k : ℕ) (hk : 0 < k) :
      getRel (iter n 3 m program k (program.map fun _ => 0)) program.length =
        (2 ^ (n ^ 3) - 1) ^^^ bad n m := by
    cases k with
    | zero => omega
    | succ k => exact settled n m k _
  constructor
  · intro k hk
    rw [answer, last k (lt_of_lt_of_le clock hk), last _ clock]
  · rw [answer, last _ clock, beq_iff_eq, xor_unchanged]
    exact bad_zero hn
