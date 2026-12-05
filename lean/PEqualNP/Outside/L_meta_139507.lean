import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

end PEqualNP.Outside.L_meta_139507_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139507_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139507_aux.witness], by decide, ?_⟩
  decide +kernel
