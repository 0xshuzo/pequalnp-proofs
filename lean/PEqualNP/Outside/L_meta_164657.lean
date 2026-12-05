import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_164657_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164657 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131717251890937856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_164657_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164657_aux.witness], by decide, ?_⟩
  decide +kernel
