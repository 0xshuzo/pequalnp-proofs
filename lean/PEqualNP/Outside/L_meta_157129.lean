import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157129

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [3, 0]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.not, [9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157129

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157129 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1521958422317045023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157129.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157129.witness]
  · decide +kernel
