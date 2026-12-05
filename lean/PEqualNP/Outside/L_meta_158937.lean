import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158937_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_158937_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414600703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158937_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158937_aux.witness], by decide, ?_⟩
  decide +kernel
