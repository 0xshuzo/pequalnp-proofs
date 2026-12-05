import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147578_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_147578_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259548201516444202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147578_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147578_aux.witness], by decide, ?_⟩
  decide +kernel
