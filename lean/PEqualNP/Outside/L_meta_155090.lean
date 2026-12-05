import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155090_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155090_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155090 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294967299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_155090_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155090_aux.witness], by decide, ?_⟩
  decide +kernel
