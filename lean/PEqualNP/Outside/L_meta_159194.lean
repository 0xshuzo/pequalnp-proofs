import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_159194_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72001518089260287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159194_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159194_aux.witness], by decide, ?_⟩
  decide +kernel
