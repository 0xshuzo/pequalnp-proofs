import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168056_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ7 : Circuit :=
  Circuit.mk [
    Gate.mk .or [2, 1], Gate.mk .or [3, 6], Gate.mk .or [1, 7], Gate.mk .and [1, 8],
    Gate.mk .and [9, 2], Gate.mk .and [4, 8], Gate.mk .or [10, 11]
  ] 12

theorem solve_168056 (f : (Fin 6 → Bool) → Bool)
    (hf : ∀ x, f x = (18445830108963717312 : ℕ).testBit (tableIndex x)) :
    HasCircuitSize 6 f 7 := by
  refine ⟨circ7, ?_, by decide, ?_⟩
  · intro g hg
    simp only [circ7, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    rw [hf x]
    revert x
    decide +kernel

end PEqualNP.Outside.L_meta_168056_aux

theorem PEqualNP.Outside.L_meta_168056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445830108963717312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact PEqualNP.Outside.L_meta_168056_aux.solve_168056 _ (fun x => rfl)
