import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146998_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146998_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782939561058143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146998_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146998_aux.witness], by decide, ?_⟩
  decide +kernel
