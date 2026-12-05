import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150655

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 4]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [4, 0]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [1, 9]⟩,
      ⟨.or, [10, 7]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_150655

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150655 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75862007366911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150655.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150655.witness]
  · decide +kernel
