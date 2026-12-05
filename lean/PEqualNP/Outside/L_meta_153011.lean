import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_153011_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153011 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661996132442658 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153011_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153011_aux.witness], by decide, ?_⟩
  decide +kernel
