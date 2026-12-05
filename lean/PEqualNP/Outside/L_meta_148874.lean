import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148874_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148874_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148874 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544274169173 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148874_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148874_aux.witness], by decide, ?_⟩
  decide +kernel
