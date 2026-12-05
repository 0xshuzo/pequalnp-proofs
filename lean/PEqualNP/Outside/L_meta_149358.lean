import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_149358_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455919965525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149358_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149358_aux.witness], by decide, ?_⟩
  decide +kernel
