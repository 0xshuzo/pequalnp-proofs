import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_148009_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3691600648915858235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148009_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148009_aux.witness], by decide, ?_⟩
  decide +kernel
