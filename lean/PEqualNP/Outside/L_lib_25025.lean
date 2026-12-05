import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25025

private def alternating (first : Bool) : ℕ → Bool
  | 0 => first
  | i + 1 => !(alternating first i)

private def coloring (n : ℕ) (first : Bool) (i : Fin (n + 1)) : Bool :=
  alternating first i.val

end PEqualNP.Outside.L_lib_25025

open PEqualNP.Outside.L_lib_25025 in
theorem PEqualNP.Outside.L_lib_25025 :
    ∀ n : ℕ, (Finset.univ.filter fun b : Fin (n + 1) → Bool =>
      ∀ u v : Fin (n + 1), u.val + 1 = v.val → b u ≠ b v).card = 2 := by
  intro n
  classical
  have hset : (Finset.univ.filter fun b : Fin (n + 1) → Bool =>
      ∀ u v : Fin (n + 1), u.val + 1 = v.val → b u ≠ b v) =
      Finset.univ.image (coloring n) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro proper
      refine ⟨b 0, ?_⟩
      funext i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        change (!(coloring n (b 0) i.castSucc)) = b i.succ
        rw [ih]
        exact (Bool.eq_not_of_ne (Ne.symm (proper i.castSucc i.succ rfl))).symm
    · rintro ⟨first, rfl⟩ u v huv
      unfold coloring
      rw [← huv, alternating]
      cases alternating first u.val <;> decide
  rw [hset, Finset.card_image_of_injective]
  · decide
  · intro a b hab
    exact congrFun hab 0
