import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147149_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_147149_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147149 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149101611076550655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147149_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147149_aux.witness], by decide, ?_⟩
  decide +kernel
