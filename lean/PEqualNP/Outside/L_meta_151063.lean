import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151063_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_151063_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521541019233952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151063_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151063_aux.witness], by decide, ?_⟩
  decide +kernel
