import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169413

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169413

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_169413 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292520605600972 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_169413.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169413.witness]
  · decide
  · decide +kernel
