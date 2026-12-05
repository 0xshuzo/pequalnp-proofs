import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150736_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (97256908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150736_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150736_aux.witness], by decide, ?_⟩
  decide +kernel
