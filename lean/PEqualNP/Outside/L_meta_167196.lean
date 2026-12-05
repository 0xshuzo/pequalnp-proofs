import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167196_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_167196_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269164748554240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167196_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167196_aux.witness], by decide, ?_⟩
  decide +kernel
