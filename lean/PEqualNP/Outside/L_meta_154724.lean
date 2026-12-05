import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154724_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_154724_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154724 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400836021223424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154724_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154724_aux.witness], by decide, ?_⟩
  decide +kernel
