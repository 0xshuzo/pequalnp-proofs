import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_146372_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735243256756087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146372_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146372_aux.witness], by decide, ?_⟩
  decide +kernel
