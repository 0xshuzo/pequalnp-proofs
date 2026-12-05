import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170880_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_170880_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170880 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3234840783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170880_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170880_aux.witness], by decide, ?_⟩
  decide +kernel
