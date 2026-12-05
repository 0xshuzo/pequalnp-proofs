import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169972_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64424510735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_169972_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169972_aux.witness], by decide, ?_⟩
  decide +kernel
