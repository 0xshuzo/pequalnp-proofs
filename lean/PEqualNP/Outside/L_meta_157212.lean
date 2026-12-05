import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157212

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_157212

theorem PEqualNP.Outside.L_meta_157212 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381209882789887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_157212.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157212.wit], by decide, ?_⟩
  decide +kernel
