import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146990_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_146990_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151917088127582207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146990_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146990_aux.witness], by decide, ?_⟩
  decide +kernel
