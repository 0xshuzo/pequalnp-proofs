import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_154545_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726408509050828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_154545_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154545_aux.witness], by decide, ?_⟩
  decide +kernel
