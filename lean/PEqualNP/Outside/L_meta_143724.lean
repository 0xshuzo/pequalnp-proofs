import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143724

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The complement of `(x₁ ∨ x₅) ∧ x₃ ∧ ¬x₄`. -/
def fiveGateCircuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fiveGateCircuitComputesTable : ∀ x : Fin 6 → Bool,
    fiveGateCircuit.eval (List.ofFn x) = (18446463698244416511 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem fiveGateCircuitFanInTwo : FanInTwo fiveGateCircuit := by
  simp [FanInTwo, fiveGateCircuit]

end PEqualNP.Outside.L_meta_143724

theorem PEqualNP.Outside.L_meta_143724 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446463698244416511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  let c := PEqualNP.Outside.L_meta_143724.fiveGateCircuit
  refine ⟨c, PEqualNP.Outside.L_meta_143724.fiveGateCircuitFanInTwo, ?_,
    PEqualNP.Outside.L_meta_143724.fiveGateCircuitComputesTable⟩
  decide
