import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170510_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 11]⟩], 12⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69320772161292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_170510_aux

theorem PEqualNP.Outside.L_meta_170510 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69320772161292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact PEqualNP.Outside.L_meta_170510_aux.upper
