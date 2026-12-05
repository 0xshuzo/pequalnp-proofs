import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170355

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [4, 5]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [5, 7]⟩,
      ⟨.and, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_170355

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_170355 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474971140010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170355.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170355.witness]
  · decide +kernel
