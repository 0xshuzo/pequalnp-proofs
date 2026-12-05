import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24715_aux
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

theorem mask_full (N n a : Nat) :
    maskOf N (fun t => dig n t a == dig n t a) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [tb_maskOf, Nat.testBit_two_pow_sub_one]
  simp

abbrev T3 : List Rule := [Rule.eq 1 1, Rule.prev 1, Rule.not 2]

theorem round_eq (n r m : Nat) (s : List Nat) :
    UniformTemplate.round n r m T3 s = [2 ^ (n ^ r) - 1, getRel s 1, (2 ^ (n ^ r) - 1) ^^^ getRel s 1] := by
  unfold UniformTemplate.round
  simp only [List.foldl_cons, List.foldl_nil, evalRule]
  rw [mask_full]
  simp [getRel]

theorem iter_succ (n r m : Nat) : ∀ (k : Nat) (s : List Nat),
    iter n r m T3 (k + 1) s = UniformTemplate.round n r m T3 (iter n r m T3 k s)
  | 0, s => rfl
  | k + 1, s => by
    show iter n r m T3 (k + 1) (UniformTemplate.round n r m T3 s) = UniformTemplate.round n r m T3 (iter n r m T3 k (UniformTemplate.round n r m T3 s))
    exact iter_succ n r m k _

theorem main (n r m k : Nat) (hk : 1 ≤ k) :
    getRel (iter n r m T3 k [0, 0, 0]) 3 = (if k = 1 then 2 ^ (n ^ r) - 1 else 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iter_succ, round_eq]
  rcases j with _ | j
  · simp [getRel, iter]
  · rw [iter_succ, round_eq]
    simp [getRel]

end PEqualNP.Outside.L_lib_24715_aux

theorem PEqualNP.Outside.L_lib_24715 : ∀ r n m k : ℕ, 1 ≤ r → 1 ≤ n → 1 ≤ k →
  PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.not 2] k [0, 0, 0]) 3 =
    (if k = 1 then 2 ^ (n ^ r) - 1 else 0) := by
  intro r n m k _ _ hk
  exact PEqualNP.Outside.L_lib_24715_aux.main n r m k hk
