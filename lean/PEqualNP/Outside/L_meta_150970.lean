import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150970

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150970

theorem PEqualNP.Outside.L_meta_150970 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073704308495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_150970.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150970.wit], by decide, ?_⟩
  decide +kernel
