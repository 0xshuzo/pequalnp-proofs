import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24601 :
  let T : List PEqualNP.UniformTemplate.Rule :=
    [PEqualNP.UniformTemplate.Rule.prev 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.prev 7, PEqualNP.UniformTemplate.Rule.and 3 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.or 4 6];
  PEqualNP.UniformTemplate.WellFormed 1 false T = true ∧
  ∀ n m : ℕ, 1 ≤ n →
    ((PEqualNP.UniformTemplate.answer n 1 m T = true ↔ (n % 4 = 1 ∨ n % 4 = 2)) ∧
     (PEqualNP.UniformTemplate.answer n 2 m T = true ↔ n % 2 = 1)) := by
  intro T
  refine ⟨by simp only [T]; decide, ?_⟩
  intro n m hn
  have hgen : ∀ r : ℕ, (PEqualNP.UniformTemplate.answer n r m T = true ↔
      ((7 * n ^ r) % 4 = 2 ∨ (7 * n ^ r) % 4 = 3)) := by
    intro r
    have hpow : 1 ≤ n ^ r := Nat.one_le_pow r n hn
    have hpos : 1 ≤ 7 * n ^ r := by omega
    set F : ℕ := 2 ^ (n ^ r) - 1 with hF
    have hF0 : F ≠ 0 := by
      have h2 : 2 ≤ 2 ^ (n ^ r) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n ^ r) := Nat.pow_le_pow_right (by norm_num) hpow
      omega
    let B : Bool → ℕ := fun b => if b then F else 0
    let G : Bool → Bool → List ℕ := fun x y =>
      [B x, B (!x), B y, B (y && !x), B (!y), B (!y && x), B (y ^^ x)]
    have hround : ∀ x y, PEqualNP.UniformTemplate.round n r m T (G x y) = G (!x) (y ^^ x) := by
      intro x y
      cases x <;> cases y <;>
        simp [PEqualNP.UniformTemplate.round, T, G, B, PEqualNP.UniformTemplate.evalRule,
          PEqualNP.UniformTemplate.getRel, ← hF]
    have hinit : PEqualNP.UniformTemplate.round n r m T (T.map fun _ => 0) = G false false := by
      simp [PEqualNP.UniformTemplate.round, T, G, B, PEqualNP.UniformTemplate.evalRule,
        PEqualNP.UniformTemplate.getRel, ← hF]
    have hadd : ∀ a b s, PEqualNP.UniformTemplate.iter n r m T (a + b) s =
        PEqualNP.UniformTemplate.iter n r m T a (PEqualNP.UniformTemplate.iter n r m T b s) := by
      intro a b
      induction b with
      | zero => intro s; rfl
      | succ b ih =>
        intro s
        rw [← Nat.add_assoc]
        exact ih (PEqualNP.UniformTemplate.round n r m T s)
    have h4 : ∀ x y, PEqualNP.UniformTemplate.iter n r m T 4 (G x y) = G x y := by
      intro x y
      show PEqualNP.UniformTemplate.iter n r m T 0 (PEqualNP.UniformTemplate.round n r m T
        (PEqualNP.UniformTemplate.round n r m T (PEqualNP.UniformTemplate.round n r m T
          (PEqualNP.UniformTemplate.round n r m T (G x y))))) = G x y
      rw [hround, hround, hround, hround]
      cases x <;> cases y <;> rfl
    have h4q : ∀ q x y, PEqualNP.UniformTemplate.iter n r m T (4 * q) (G x y) = G x y := by
      intro q
      induction q with
      | zero => intro x y; rfl
      | succ q ih => intro x y; rw [Nat.mul_succ, hadd, h4, ih]
    have hlen : T.length = 7 := rfl
    have hK : PEqualNP.UniformTemplate.iter n r m T (T.length * n ^ r) (T.map fun _ => 0)
        = PEqualNP.UniformTemplate.iter n r m T ((7 * n ^ r - 1) % 4) (G false false) := by
      have e1 : T.length * n ^ r = ((7 * n ^ r - 1) % 4 + 4 * ((7 * n ^ r - 1) / 4)) + 1 := by
        rw [Nat.mod_add_div, hlen]
        omega
      rw [e1]
      show PEqualNP.UniformTemplate.iter n r m T ((7 * n ^ r - 1) % 4 + 4 * ((7 * n ^ r - 1) / 4))
        (PEqualNP.UniformTemplate.round n r m T (T.map fun _ => 0)) = _
      rw [hinit, hadd, h4q]
    simp only [PEqualNP.UniformTemplate.answer]
    rw [hK]
    simp only [hlen, ← hF]
    have hj : (7 * n ^ r - 1) % 4 = 0 ∨ (7 * n ^ r - 1) % 4 = 1 ∨ (7 * n ^ r - 1) % 4 = 2 ∨
        (7 * n ^ r - 1) % 4 = 3 := by omega
    rcases hj with h | h | h | h <;> rw [h] <;> simp only [PEqualNP.UniformTemplate.iter, hround] <;>
      simp [G, B, PEqualNP.UniformTemplate.getRel, Ne.symm hF0] <;> omega
  have hmod2 : ((7 * n ^ 2) % 4 = 2 ∨ (7 * n ^ 2) % 4 = 3) ↔ n % 2 = 1 := by
    have e : (7 * n ^ 2) % 4 = (7 % 4) * ((n % 4) * (n % 4) % 4) % 4 := by
      rw [Nat.mul_mod 7 (n ^ 2) 4, Nat.pow_mod n 2 4, pow_two (n % 4)]
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with h | h | h | h <;> rw [e, h] <;> omega
  exact ⟨(hgen 1).trans (by rw [pow_one]; omega), (hgen 2).trans hmod2⟩
