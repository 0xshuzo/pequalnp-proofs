import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_168457_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987177248027115520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168457_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168457_aux.witness], by decide, ?_⟩
  decide +kernel
