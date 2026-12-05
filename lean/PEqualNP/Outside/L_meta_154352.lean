import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_154352_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395255598777344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154352_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154352_aux.witness], by decide, ?_⟩
  decide +kernel
