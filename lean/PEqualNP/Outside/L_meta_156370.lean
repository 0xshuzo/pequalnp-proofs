import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156370

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_156370

theorem PEqualNP.Outside.L_meta_156370 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14251014045867246853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156370.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156370.wit], by decide, ?_⟩
  decide +kernel
