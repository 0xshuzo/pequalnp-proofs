import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152349_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩], 10⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9163276212337540906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_152349_aux

theorem PEqualNP.Outside.L_meta_152349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9163276212337540906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact PEqualNP.Outside.L_meta_152349_aux.upper
