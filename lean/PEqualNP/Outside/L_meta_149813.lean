import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149813

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_149813

theorem PEqualNP.Outside.L_meta_149813 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542121117941888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_149813.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149813.wit], by decide, ?_⟩
  decide +kernel
