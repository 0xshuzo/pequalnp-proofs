import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147674_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  Circuit.mk [
    Gate.mk .and [2, 5], Gate.mk .not [6], Gate.mk .or [0, 7], Gate.mk .or [8, 3]
  ] 9

theorem solve_147674 (f : (Fin 6 → Bool) → Bool)
    (hf : ∀ x, f x = (x 0 || !x 2 || !x 5 || x 3)) : HasCircuitSize 6 f 4 := by
  refine ⟨circ, ?_, by decide, ?_⟩
  · intro g hg
    simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    rw [hf x]
    revert x
    decide +kernel

end PEqualNP.Outside.L_meta_147674_aux

theorem PEqualNP.Outside.L_meta_147674 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225731975315455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact PEqualNP.Outside.L_meta_147674_aux.solve_147674 _ (by decide +kernel)
