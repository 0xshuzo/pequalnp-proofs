import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [8, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_158929_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216323083710540448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158929_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158929_aux.witness], by decide, ?_⟩
  decide +kernel
