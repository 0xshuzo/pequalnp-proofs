import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164866_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700865167277887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164866_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164866_aux.witness], by decide, ?_⟩
  decide +kernel
