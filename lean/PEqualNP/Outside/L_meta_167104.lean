import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_167104_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289037497951387648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167104_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167104_aux.witness], by decide, ?_⟩
  decide +kernel
