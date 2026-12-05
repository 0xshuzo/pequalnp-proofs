import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152336

def circuit : CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 5]⟩,
    ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_152336

theorem PEqualNP.Outside.L_meta_152336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999639999283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_152336.circuit, ?_, by decide, ?_⟩
  · simp [MetaComplexity.FanInTwo, L_meta_152336.circuit]
  · decide +kernel
