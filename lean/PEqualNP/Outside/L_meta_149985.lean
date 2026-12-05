import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149985_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838319797824192511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149985_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149985_aux.witness], by decide, ?_⟩
  decide +kernel
