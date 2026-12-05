import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_144001_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073440063471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144001_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144001_aux.witness], by decide, ?_⟩
  decide +kernel
