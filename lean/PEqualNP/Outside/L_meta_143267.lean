import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143267

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The circuit computes `x₀ ∨ (x₂ ∧ ¬(x₃ ∨ x₅))`. -/
def fourGateCircuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fourGateCircuitComputesTable : ∀ x : Fin 6 → Bool,
    fourGateCircuit.eval (List.ofFn x) = (12297829382478277370 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem fourGateCircuitFanInTwo : FanInTwo fourGateCircuit := by
  simp [FanInTwo, fourGateCircuit]

end PEqualNP.Outside.L_meta_143267

theorem PEqualNP.Outside.L_meta_143267 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (12297829382478277370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  let c := PEqualNP.Outside.L_meta_143267.fourGateCircuit
  refine ⟨c, PEqualNP.Outside.L_meta_143267.fourGateCircuitFanInTwo, ?_,
    PEqualNP.Outside.L_meta_143267.fourGateCircuitComputesTable⟩
  decide
