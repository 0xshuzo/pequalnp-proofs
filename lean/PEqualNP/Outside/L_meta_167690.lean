import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167690

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.or, [3, 2]⟩,
      ⟨.and, [5, 0]⟩,
      ⟨.or, [6, 8]⟩,
      ⟨.and, [7, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_167690

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_167690 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295108388978753520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167690.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167690.witness]
  · decide +kernel
