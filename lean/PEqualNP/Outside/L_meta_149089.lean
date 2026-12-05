import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_149089_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398893284702355440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149089_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149089_aux.witness], by decide, ?_⟩
  decide +kernel
