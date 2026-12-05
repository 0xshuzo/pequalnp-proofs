import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156357

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_156357

theorem PEqualNP.Outside.L_meta_156357 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659001000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156357.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156357.wit], by decide, ?_⟩
  decide +kernel
