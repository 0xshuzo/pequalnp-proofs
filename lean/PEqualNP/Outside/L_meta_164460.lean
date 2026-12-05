import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164460

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_164460

theorem PEqualNP.Outside.L_meta_164460 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3722788042841915392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_164460.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164460.wit], by decide, ?_⟩
  decide +kernel
