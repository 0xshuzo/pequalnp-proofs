import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_149993_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556426588344320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149993_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149993_aux.witness], by decide, ?_⟩
  decide +kernel
