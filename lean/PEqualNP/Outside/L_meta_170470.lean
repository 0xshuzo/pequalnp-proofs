import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170470

def myCircuit : CircuitLowerBounds.Circuit :=
  { gates := [
      ⟨CircuitLowerBounds.GateOp.and, [1, 0]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [3, 4]⟩,
      ⟨CircuitLowerBounds.GateOp.not, [7]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [5, 2]⟩,
      ⟨CircuitLowerBounds.GateOp.or, [8, 6]⟩,
      ⟨CircuitLowerBounds.GateOp.and, [10, 9]⟩
    ],
    output := 11 }

end PEqualNP.Outside.L_meta_170470

theorem PEqualNP.Outside.L_meta_170470 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838264016944791792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  open PEqualNP.Outside.L_meta_170470 in
  refine ⟨myCircuit, ?_, ?_, ?_⟩
  · unfold MetaComplexity.FanInTwo
    simp [myCircuit]
  · decide
  · decide
