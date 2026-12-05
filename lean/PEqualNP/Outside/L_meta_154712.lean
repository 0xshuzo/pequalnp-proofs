import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154712

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154712

theorem PEqualNP.Outside.L_meta_154712 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1035087118335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154712.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_154712.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
