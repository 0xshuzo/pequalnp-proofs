import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146584_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_146584_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743730112167695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146584_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146584_aux.witness], by decide, ?_⟩
  decide +kernel
