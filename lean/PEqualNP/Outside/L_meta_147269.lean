import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147269_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_147269_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147269 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641545562910960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147269_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147269_aux.witness], by decide, ?_⟩
  decide +kernel
