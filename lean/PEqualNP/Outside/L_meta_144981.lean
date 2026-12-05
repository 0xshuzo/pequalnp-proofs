import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144981

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.and, [1, 4]⟩,
      ⟨.or, [6, 2]⟩,
      ⟨.and, [0, 7]⟩],
      output := 8 }

end PEqualNP.Outside.L_meta_144981

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144981 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153140206344118432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144981.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144981.witness]
  · decide +kernel
