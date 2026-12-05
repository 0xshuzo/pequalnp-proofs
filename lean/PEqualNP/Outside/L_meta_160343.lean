import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160343_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_160343_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258966854860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160343_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160343_aux.witness], by decide, ?_⟩
  decide +kernel
