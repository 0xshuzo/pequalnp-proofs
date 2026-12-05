import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_160008_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442803363905404917 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160008_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160008_aux.witness], by decide, ?_⟩
  decide +kernel
