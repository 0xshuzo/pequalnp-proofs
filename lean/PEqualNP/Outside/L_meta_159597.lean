import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159597_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_159597_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159597 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374948167700508160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159597_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159597_aux.witness], by decide, ?_⟩
  decide +kernel
