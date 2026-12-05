import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139544_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_139544_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639212082995360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139544_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139544_aux.witness], by decide, ?_⟩
  decide +kernel
