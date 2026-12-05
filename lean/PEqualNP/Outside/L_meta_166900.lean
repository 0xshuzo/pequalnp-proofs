import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166900_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_166900_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445618178080899072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166900_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166900_aux.witness], by decide, ?_⟩
  decide +kernel
