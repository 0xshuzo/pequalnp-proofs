import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159221_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.and, [10, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_159221_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159221 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (273597852336000972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159221_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159221_aux.witness], by decide, ?_⟩
  decide +kernel
