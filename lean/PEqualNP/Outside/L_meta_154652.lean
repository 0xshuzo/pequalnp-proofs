import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154652

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [0, 1]⟩,
      ⟨.and, [3, 1]⟩,
      ⟨.and, [4, 7]⟩,
      ⟨.not, [2]⟩,
      ⟨.and, [8, 9]⟩,
      ⟨.or, [6, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_154652

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154652 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10126493882197248136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_154652.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154652.witness]
  · decide +kernel
