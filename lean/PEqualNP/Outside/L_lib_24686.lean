import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24686 : (∀ (N : ℕ) (p : ℕ → Bool),
  PEqualNP.UniformTemplate.maskOf N p < 2 ^ N ∧
  PEqualNP.UniformTemplate.maskOf N (fun _ => true) = 2 ^ N - 1 ∧
  PEqualNP.UniformTemplate.maskOf N (fun _ => false) = 0) := by
  intro N p
  induction N with
  | zero => simp [PEqualNP.UniformTemplate.maskOf]
  | succ n ih =>
    have step (q : ℕ → Bool) :
        PEqualNP.UniformTemplate.maskOf (n + 1) q =
        if q n then PEqualNP.UniformTemplate.maskOf n q ||| 2 ^ n
        else PEqualNP.UniformTemplate.maskOf n q := by
      simp [PEqualNP.UniformTemplate.maskOf, List.range_succ, List.foldl_append,
        Nat.shiftLeft_eq]
    obtain ⟨hp, ht, hf⟩ := ih
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    constructor
    · rw [step, pow_succ]
      split
      · rw [Nat.or_two_pow_eq_add_of_lt hp]
        omega
      · omega
    · constructor
      · rw [step, if_pos rfl, ht, pow_succ,
          Nat.or_two_pow_eq_add_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]
        omega
      · simpa only [step, Bool.false_eq_true, ite_false] using hf
