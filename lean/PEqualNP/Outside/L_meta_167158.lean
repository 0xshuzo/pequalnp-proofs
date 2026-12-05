import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167158_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700865537867775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167158_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167158_aux.witness], by decide, ?_⟩
  decide +kernel
