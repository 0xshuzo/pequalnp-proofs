import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_151175_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855995686912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151175_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151175_aux.witness], by decide, ?_⟩
  decide +kernel
