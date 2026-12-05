import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146983_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146983_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527593555999304192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146983_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146983_aux.witness], by decide, ?_⟩
  decide +kernel
