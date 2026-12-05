import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171266

open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.and, [12, 4]⟩], 13⟩

end PEqualNP.Outside.L_meta_171266

theorem PEqualNP.Outside.L_meta_171266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288071586716319744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_171266.wit,
    by simp [PEqualNP.Outside.L_meta_171266.wit, PEqualNP.MetaComplexity.FanInTwo],
    by decide,
    by decide +kernel⟩
