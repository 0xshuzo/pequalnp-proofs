import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_160313_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160313 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374878897142542080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160313_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_160313_aux.witness], by decide, ?_⟩
  decide +kernel
