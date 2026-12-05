import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24999

open PEqualNP.UniformTemplate

theorem testBit_foldMask (p : ℕ → Bool) (t : ℕ) (l : List ℕ) (m : ℕ) :
    Nat.testBit (l.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) m) t =
      (m.testBit t || l.any (fun i => decide (i = t) && p i)) := by
  induction l generalizing m with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    by_cases hi : p i = true
    · simp [hi, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [hi]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    Nat.testBit (maskOf N p) t = (decide (t < N) && p t) := by
  rw [maskOf, testBit_foldMask]
  apply Bool.eq_iff_iff.mpr
  simp

end PEqualNP.Outside.L_lib_24999

theorem PEqualNP.Outside.L_lib_24999 : (
  ∀ (n r m a w : ℕ) (prv : List ℕ), 1 ≤ n → w < 2 ^ (n ^ r) →
    (∀ t v : ℕ, t < n ^ r → v < n → Nat.testBit w (PEqualNP.UniformTemplate.setDig n t a v) = Nat.testBit w t) →
    PEqualNP.UniformTemplate.evalRule n r m prv [w] (PEqualNP.UniformTemplate.Rule.ex a 1) = w
  ) := by
  intro n r m a w prv hn hw hfix
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [PEqualNP.UniformTemplate.evalRule, PEqualNP.UniformTemplate.getRel, show [w].getD (1 - 1) 0 = w from rfl]
  rw [PEqualNP.Outside.L_lib_24999.testBit_maskOf]
  by_cases ht : t < n ^ r
  · simp only [ht, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨v, hv, hb⟩
      rw [List.mem_range] at hv
      rw [← hfix t v ht hv]; exact hb
    · intro hb
      exact ⟨0, List.mem_range.mpr hn, by rw [hfix t 0 ht hn]; exact hb⟩
  · simp only [ht, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    calc w < 2 ^ (n ^ r) := hw
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
