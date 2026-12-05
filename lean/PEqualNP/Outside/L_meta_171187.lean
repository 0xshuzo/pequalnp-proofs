import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171187

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [4, 3]⟩,
      ⟨.or, [1, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [2, 8]⟩,
      ⟨.and, [5, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_171187

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_171187 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362489213445996544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_171187.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171187.witness]
  · decide +kernel
