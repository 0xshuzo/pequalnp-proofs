import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_147337_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446674533894046916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147337_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147337_aux.witness], by decide, ?_⟩
  decide +kernel
