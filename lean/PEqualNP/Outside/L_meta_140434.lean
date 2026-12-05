import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140434_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967589559402410 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140434_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140434_aux.witness], by decide, ?_⟩
  decide +kernel
