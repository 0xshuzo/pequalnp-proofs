import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164692

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩,
    ⟨.and, [0, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_164692

set_option maxRecDepth 65536 in
theorem PEqualNP.Outside.L_meta_164692 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906293352960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_164692.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, L_meta_164692.witness]
  · decide
  · decide +kernel
