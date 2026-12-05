import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158985_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_158985_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158985 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259541573517967360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158985_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158985_aux.witness], by decide, ?_⟩
  decide +kernel
