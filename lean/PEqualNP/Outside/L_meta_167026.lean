import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167026_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_167026_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379620733096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167026_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167026_aux.witness], by decide, ?_⟩
  decide +kernel
