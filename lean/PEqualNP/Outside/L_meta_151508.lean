import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151508_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩], 10⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743562608443264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_151508_aux

theorem PEqualNP.Outside.L_meta_151508 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743562608443264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact PEqualNP.Outside.L_meta_151508_aux.upper
