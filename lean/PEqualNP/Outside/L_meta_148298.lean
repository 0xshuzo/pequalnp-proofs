import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_148298_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742961312956416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148298_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148298_aux.witness], by decide, ?_⟩
  decide +kernel
