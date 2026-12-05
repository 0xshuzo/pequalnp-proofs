import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166332

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [9, 8]⟩,
    ⟨GateOp.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_166332

theorem PEqualNP.Outside.L_meta_166332 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070475694079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166332.wit,
    by simp [PEqualNP.Outside.L_meta_166332.wit, PEqualNP.MetaComplexity.FanInTwo],
    by decide,
    by decide +kernel⟩
