import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150835_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_150835_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150835 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432385332319092735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150835_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150835_aux.witness], by decide, ?_⟩
  decide +kernel
