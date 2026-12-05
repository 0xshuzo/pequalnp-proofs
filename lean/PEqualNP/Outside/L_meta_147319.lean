import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147319

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 0]⟩,
      ⟨.and, [2, 5]⟩,
      ⟨.not, [7]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.or, [8, 0]⟩,
      ⟨.or, [9, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_147319

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147319 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424137771045093375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147319.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147319.witness]
  · decide +kernel
