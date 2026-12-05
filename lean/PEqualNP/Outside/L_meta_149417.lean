import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149417_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_149417_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288822042916028416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149417_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149417_aux.witness], by decide, ?_⟩
  decide +kernel
