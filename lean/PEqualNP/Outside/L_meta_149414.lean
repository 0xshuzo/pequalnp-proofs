import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_149414_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520588705792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149414_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149414_aux.witness], by decide, ?_⟩
  decide +kernel
