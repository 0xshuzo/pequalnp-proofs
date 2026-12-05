import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [3]⟩,
      ⟨.or, [5, 2]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.and, [0, 6]⟩,
      ⟨.or, [8, 1]⟩,
      ⟨.or, [10, 9]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_169294

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169294 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659153662 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169294.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169294.witness]
  · decide +kernel
