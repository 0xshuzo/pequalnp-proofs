import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167368

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_167368

theorem PEqualNP.Outside.L_meta_167368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900703046908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167368.wit,
    by simp [PEqualNP.Outside.L_meta_167368.wit, PEqualNP.MetaComplexity.FanInTwo],
    by decide,
    by decide +kernel⟩
