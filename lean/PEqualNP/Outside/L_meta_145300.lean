import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145300

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 2]⟩,
      ⟨.or, [5, 0]⟩,
      ⟨.and, [7, 6]⟩,
      ⟨.and, [1, 8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_145300

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_145300 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034566537382024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145300.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_145300.witness]
  · decide +kernel
