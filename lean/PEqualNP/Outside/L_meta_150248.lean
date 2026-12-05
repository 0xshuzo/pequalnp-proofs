import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150248

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 5]⟩,
      ⟨.and, [2, 1]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.or, [8, 7]⟩,
      ⟨.not, [9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_150248

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_150248 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17802464409370431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150248.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150248.witness]
  · decide +kernel
