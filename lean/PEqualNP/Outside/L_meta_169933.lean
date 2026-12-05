import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169933_aux

def ub_wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 5]⟩], 10⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365775340168806400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨ub_wit, by simp [ub_wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_169933_aux

theorem PEqualNP.Outside.L_meta_169933 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365775340168806400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact PEqualNP.Outside.L_meta_169933_aux.upper
