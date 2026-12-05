import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_158844_aux

private def witness : Circuit :=
  ⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 1]⟩,
    ⟨.or, [7, 0]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_158844_aux

open PEqualNP.Outside.L_meta_158844_aux

theorem PEqualNP.Outside.L_meta_158844 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954903071459464 : ℕ).testBit (tableIndex x)) 6 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
