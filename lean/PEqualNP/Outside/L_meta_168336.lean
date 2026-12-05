import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168336

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_168336

theorem PEqualNP.Outside.L_meta_168336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342354087149567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_168336.wit,
    by simp [PEqualNP.Outside.L_meta_168336.wit, PEqualNP.MetaComplexity.FanInTwo],
    by decide,
    by decide +kernel⟩
