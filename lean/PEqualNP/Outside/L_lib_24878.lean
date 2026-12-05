import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24878

open PEqualNP.UniformTemplate

private theorem mask_bit (p : ℕ → Bool) (N t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  induction N with
  | zero => simp [maskOf]
  | succ N ih =>
    simp only [maskOf, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at *
    split
    next h =>
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq]
      by_cases he : N = t
      · subst t; simp [h]
      · simp [he, show (t < N + 1) ↔ t < N by omega]
    next h =>
      rw [ih]
      by_cases he : N = t
      · subst t; simp [h]
      · rw [show (t < N + 1) ↔ t < N by omega]

private def pack (n x y z : ℕ) := x + n * (y + n * z)

private theorem coords {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    pack n x y z < n ^ 3 ∧ dig n (pack n x y z) 1 = x ∧
    dig n (pack n x y z) 2 = y ∧ dig n (pack n x y z) 3 = z := by
  have hn : 0 < n := by omega
  have bound (a b c : ℕ) (ha : a < n) (hb : b < c) : a + n * b < n * c := by
    have := Nat.mul_le_mul_left n hb
    rw [Nat.mul_succ] at this
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show n ^ 3 = n * (n * n) by ring]
    exact bound _ _ _ hx (bound _ _ _ hy hz)
  · simp [pack, dig, Nat.mod_eq_of_lt hx]
  · change (pack n x y z / n ^ 1) % n = y
    simp [pack, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  · change (pack n x y z / n ^ 2) % n = z
    simp [pow_two, ← Nat.div_div_eq_div_mul, pack, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hz]

private def rules : List Rule := [.lt 3 1, .lt 2 3, .and 1 2, .lt 2 1,
  .ex 3 3, .not 5, .and 4 6]

private def ltMask (n a b : ℕ) := maskOf (n ^ 3) fun t => decide (dig n t a < dig n t b)

private theorem oneRound (n m : ℕ) (s : List ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : t < n ^ 3) :
    (getRel (round n 3 m rules s) 7).testBit t = true ↔ dig n t 1 = dig n t 2 + 1 := by
  let x := t % n
  let y := (t / n) % n
  let z := t / n / n
  have hx : x < n := Nat.mod_lt _ hn
  have hy : y < n := Nat.mod_lt _ hn
  have hz : z < n := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa only [pow_succ, pow_zero, one_mul] using ht
  have hp : t = pack n x y z := (Nat.mod_add_div t n).symm.trans
    (congrArg (fun q => x + n * q) (Nat.mod_add_div (t / n) n).symm)
  obtain ⟨_, h1, h2, h3⟩ := coords hx hy hz
  have setv (v : ℕ) : setDig n t 3 v = pack n x y v := by
    rw [hp, setDig, h3]
    change pack n x y z - z * n ^ 2 + v * n ^ 2 = pack n x y v
    simp only [pack, Nat.mul_add, pow_two, ← Nat.mul_assoc, Nat.mul_comm z (n*n),
      Nat.mul_comm v (n*n)]
    omega
  let between := ltMask n 3 1 &&& ltMask n 2 3
  have middle (v : ℕ) (hv : v < n) :
      between.testBit (setDig n t 3 v) = true ↔ v < x ∧ y < v := by
    obtain ⟨hb, ha, hc, hd⟩ := coords hx hy hv
    simp [between, ltMask, setv, Nat.testBit_and, mask_bit, hb, ha, hc, hd]
  let ex := maskOf (n ^ 3) fun u => (List.range n).any fun v =>
    between.testBit (setDig n u 3 v)
  have hex : ex.testBit t = true ↔ ∃ v, v < n ∧ v < x ∧ y < v := by
    simp only [ex, mask_bit, ht, true_and, List.any_eq_true, List.mem_range]
    exact exists_congr fun v => and_congr_right fun hv => middle v hv
  change ((ltMask n 2 1) &&& ((2 ^ (n ^ 3) - 1) ^^^ ex)).testBit t = true ↔ _
  have a : dig n t 1 = x := hp ▸ h1
  have b : dig n t 2 = y := hp ▸ h2
  simp only [Nat.testBit_and, Bool.and_eq_true, ltMask, mask_bit, ht, true_and,
    decide_eq_true_eq, a, b, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_true, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, hex]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra h
    exact hno ⟨y + 1, by omega, by omega, by omega⟩
  · rintro he
    exact ⟨by omega, by rintro ⟨v, _, h, h'⟩; omega⟩

end PEqualNP.Outside.L_lib_24878

theorem PEqualNP.Outside.L_lib_24878 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.lt 2 3, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 3 3, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 4 6]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 7) t = true ↔ PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 2 + 1)) := by
  intro n m k hn hk
  change ∀ t, t < n ^ 3 → ((PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter
    n 3 m L_lib_24878.rules k (L_lib_24878.rules.map fun _ => 0)) 7).testBit t = true ↔
      PEqualNP.UniformTemplate.dig n t 1 = PEqualNP.UniformTemplate.dig n t 2 + 1)
  generalize L_lib_24878.rules.map (fun _ => (0 : ℕ)) = s
  cases k with
  | zero => omega
  | succ k =>
    induction k generalizing s with
    | zero => exact L_lib_24878.oneRound n m s hn
    | succ k ih => exact ih (PEqualNP.UniformTemplate.round n 3 m L_lib_24878.rules s) (by omega)
