import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158685_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 9]⟩], 10⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072278245375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_158685_aux

theorem PEqualNP.Outside.L_meta_158685 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072278245375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact PEqualNP.Outside.L_meta_158685_aux.upper
