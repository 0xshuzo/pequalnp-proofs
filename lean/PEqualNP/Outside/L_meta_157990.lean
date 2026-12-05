import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157990

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [0, 5]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.not, [7]⟩,
      ⟨.or, [8, 1]⟩,
      ⟨.and, [3, 9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_157990

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_157990 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700029562910211840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157990.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157990.witness]
  · decide +kernel
