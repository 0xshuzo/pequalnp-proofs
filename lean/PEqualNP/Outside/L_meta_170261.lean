import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170261_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [9, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_170261_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076556860322532556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170261_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170261_aux.witness], by decide, ?_⟩
  decide +kernel
