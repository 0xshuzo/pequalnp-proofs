import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_151648_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900871540479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151648_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151648_aux.witness], by decide, ?_⟩
  decide +kernel
