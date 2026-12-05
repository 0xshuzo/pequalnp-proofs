import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149972_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720893766920896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149972_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149972_aux.witness], by decide, ?_⟩
  decide +kernel
