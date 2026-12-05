import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155463

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155463

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155463 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (562958560067839 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155463.witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155463.witness]
