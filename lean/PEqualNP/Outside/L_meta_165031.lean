import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165031

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 2]⟩,
   ⟨.and, [1, 5]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.not, [8]⟩,
   ⟨.and, [9, 7]⟩,
   ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_165031

theorem PEqualNP.Outside.L_meta_165031 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297833797699414698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_165031.circuit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_165031.circuit,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide
  · decide +kernel
