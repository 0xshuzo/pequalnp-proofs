import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156963_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_156963_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156963 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906276661760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156963_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156963_aux.witness], by decide, ?_⟩
  decide +kernel
