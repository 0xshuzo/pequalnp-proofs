import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158879_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_158879_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158879 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090133995471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158879_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158879_aux.witness], by decide, ?_⟩
  decide +kernel
