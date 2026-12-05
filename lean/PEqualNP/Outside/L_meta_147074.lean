import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 4]⟩,
      ⟨.or, [2, 6]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [8, 3]⟩,
      ⟨.and, [9, 7]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_147074

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_147074 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414958320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147074.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147074.witness]
  · decide +kernel
