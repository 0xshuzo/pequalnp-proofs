import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164867_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_164867_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6052912667385938944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164867_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164867_aux.witness], by decide, ?_⟩
  decide +kernel
