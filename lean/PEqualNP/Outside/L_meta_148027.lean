import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [9, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_148027_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216395977895505132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148027_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148027_aux.witness], by decide, ?_⟩
  decide +kernel
