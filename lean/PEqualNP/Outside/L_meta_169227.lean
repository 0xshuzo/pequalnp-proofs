import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169227

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.not, [4]⟩,
      ⟨.and, [6, 0]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.and, [8, 5]⟩,
      ⟨.not, [9]⟩],
      output := 10 }

end PEqualNP.Outside.L_meta_169227

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_169227 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085091558547521535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169227.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169227.witness]
  · decide +kernel
