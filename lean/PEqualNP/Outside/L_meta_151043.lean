import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151043

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_151043

theorem PEqualNP.Outside.L_meta_151043 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425351649048657715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_151043.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151043.wit], by decide, ?_⟩
  decide +kernel
