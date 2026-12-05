import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146668

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [3, 0]⟩,
      ⟨.not, [6]⟩,
      ⟨.or, [1, 7]⟩,
      ⟨.and, [4, 1]⟩,
      ⟨.and, [8, 4]⟩,
      ⟨.and, [5, 10]⟩,
      ⟨.or, [11, 9]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_146668

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_146668 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14761955157026275328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_146668.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_146668.witness]
  · decide +kernel
