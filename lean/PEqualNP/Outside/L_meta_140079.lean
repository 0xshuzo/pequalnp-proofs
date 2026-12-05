import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140079

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [1]⟩,
      ⟨.or, [4, 2]⟩,
      ⟨.or, [6, 0]⟩,
      ⟨.or, [8, 7]⟩],
      output := 9 }

end PEqualNP.Outside.L_meta_140079

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_140079 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739658483170299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140079.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_140079.witness]
  · decide +kernel
