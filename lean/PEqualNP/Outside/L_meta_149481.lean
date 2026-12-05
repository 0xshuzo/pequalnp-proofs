import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149481_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149481_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646761748679325559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149481_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_149481_aux.witness], by decide, ?_⟩
  decide +kernel
