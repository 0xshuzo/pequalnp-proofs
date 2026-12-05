import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170011 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157443869215822097 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let witness : Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 2]⟩,
      ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
