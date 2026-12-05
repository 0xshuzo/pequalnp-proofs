import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_432 :
∀ d q : ℕ, 3 ≤ d → 4 < q →
  let m := q
  let T := (2 * d - 3) * Nat.log 2 q - 1
  let L := 2 ^ T
  let r := 3 * d * (Nat.log 2 q + 1)
  let t := 4 * d - 1
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
  let M := d * s + 2 * d + 1
  let l := Nat.sqrt (Nat.log 2 q)
  let k := s + l * (l - 1)
  4 * (q ^ d) ^ 2 * (q ^ d).choose s < m ^ M := by
  intro d q _ hq
  let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * (3 * d * (Nat.log 2 q + 1))
  let e := d * s + 2 * d
  change 4 * (q ^ d) ^ 2 * (q ^ d).choose s < q ^ (e + 1)
  have positive : 0 < q ^ e := Nat.pow_pos (by omega)
  calc
    4 * (q ^ d) ^ 2 * (q ^ d).choose s ≤ 4 * (q ^ d) ^ 2 * (q ^ d) ^ s :=
      Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = 4 * q ^ e := by
      rw [Nat.mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact congrArg (fun exponent : ℕ => 4 * q ^ exponent) (by dsimp [e]; omega)
    _ < q * q ^ e := Nat.mul_lt_mul_of_pos_right hq positive
    _ = q ^ (e + 1) := by rw [pow_succ, Nat.mul_comm q]
