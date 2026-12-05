import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149027_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214294590463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149027_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149027_aux.witness], by decide, ?_⟩
  decide +kernel
