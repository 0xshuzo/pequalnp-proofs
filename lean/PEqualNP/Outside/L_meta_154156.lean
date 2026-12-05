import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_154156_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403510726640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_154156_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154156_aux.witness], by decide, ?_⟩
  decide +kernel
