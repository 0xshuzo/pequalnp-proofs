import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_168424_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308711095500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168424_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168424_aux.witness], by decide, ?_⟩
  decide +kernel
