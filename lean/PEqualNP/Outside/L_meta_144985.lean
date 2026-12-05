import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144985

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [7, 5]⟩,
      ⟨.not, [8]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_144985

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144985 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294923605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144985.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144985.witness]
  · decide +kernel
