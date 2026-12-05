import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169802

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 0]⟩,
      ⟨.and, [3, 2]⟩,
      ⟨.or, [7, 6]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.and, [8, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_169802

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169802 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837185398831104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169802.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169802.witness]
  · decide +kernel
