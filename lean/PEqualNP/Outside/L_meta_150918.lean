import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_150918_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150918 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147518332943753050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150918_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150918_aux.witness], by decide, ?_⟩
  decide +kernel
