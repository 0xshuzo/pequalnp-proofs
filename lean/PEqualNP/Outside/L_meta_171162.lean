import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171162

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [5, 4]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.or, [1, 0]⟩,
      ⟨.not, [8]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [3, 9]⟩,
      ⟨.and, [10, 11]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_171162

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171162 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56148964225809 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171162.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171162.witness]
  · decide +kernel
