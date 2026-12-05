import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154556

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [2, 4]⟩,
      ⟨.and, [5, 0]⟩,
      ⟨.or, [5, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [9, 2]⟩,
      ⟨.or, [11, 10]⟩],
      output := 12 }

end PEqualNP.Outside.L_meta_154556

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_154556 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213829741019135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_154556.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154556.witness]
  · decide +kernel
