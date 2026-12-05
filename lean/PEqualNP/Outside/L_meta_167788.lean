import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167788

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_167788

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_167788 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977905715120264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167788.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167788.witness]
  · decide
  · decide +kernel
