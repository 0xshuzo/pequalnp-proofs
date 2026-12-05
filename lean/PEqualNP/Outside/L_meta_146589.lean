import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_146589_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925686352797525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146589_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146589_aux.witness], by decide, ?_⟩
  decide +kernel
