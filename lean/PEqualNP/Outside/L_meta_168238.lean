import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_168238_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480599421120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168238_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168238_aux.witness], by decide, ?_⟩
  decide +kernel
