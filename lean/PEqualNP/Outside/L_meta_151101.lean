import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151101_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151101_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967224490524535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_151101_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151101_aux.witness], by decide, ?_⟩
  decide +kernel
