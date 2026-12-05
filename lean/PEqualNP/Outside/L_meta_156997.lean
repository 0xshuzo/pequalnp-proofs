import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156997

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_156997

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156997 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446744073002112341 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156997.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156997.witness]
