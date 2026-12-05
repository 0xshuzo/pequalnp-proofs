import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169252_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [8, 0]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169252_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169252 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153224095645363436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169252_aux.witness, PEqualNP.Outside.L_meta_169252_aux.h_fan, by decide, by decide +kernel⟩
