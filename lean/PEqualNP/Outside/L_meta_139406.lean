import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_139406_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446537369818448896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139406_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_139406_aux.witness], by decide, ?_⟩
  decide +kernel
