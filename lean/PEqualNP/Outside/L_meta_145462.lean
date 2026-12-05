import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_145462_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690878619648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145462_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145462_aux.witness], by decide, ?_⟩
  decide +kernel
