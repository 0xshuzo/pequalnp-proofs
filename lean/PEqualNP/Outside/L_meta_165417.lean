import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.or, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165417_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_165417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209586539258 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165417_aux.witness, PEqualNP.Outside.L_meta_165417_aux.h_fan, by decide +kernel, by decide +kernel⟩
