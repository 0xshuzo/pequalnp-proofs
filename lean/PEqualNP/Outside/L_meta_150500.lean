import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150500_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557426473572447027 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150500_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150500_aux.witness], by decide, ?_⟩
  decide +kernel
