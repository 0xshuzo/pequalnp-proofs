import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13781014858599497727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let witness : Circuit :=
    ⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [8, 7]⟩,
      ⟨.not, [9]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
