import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161200_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_161200_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_161200 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102532188962800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_161200_aux.witness, PEqualNP.Outside.L_meta_161200_aux.h_fan, by decide +kernel, by decide +kernel⟩
