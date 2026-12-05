import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154776

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [4, 1]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.and, [0, 7]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [5, 4]⟩,
      ⟨.or, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_154776

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154776 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446558631338268503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154776.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154776.witness]
  · decide +kernel
