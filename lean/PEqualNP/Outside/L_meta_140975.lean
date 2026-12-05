import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140975_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_140975_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446471433480505352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140975_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140975_aux.witness], by decide, ?_⟩
  decide +kernel
