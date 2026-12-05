import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144989

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
    { gates := [
      ⟨.or, [5, 1]⟩,
      ⟨.or, [3, 3]⟩,
      ⟨.and, [4, 6]⟩,
      ⟨.and, [6, 0]⟩,
      ⟨.and, [8, 7]⟩,
      ⟨.or, [9, 10]⟩],
      output := 11 }

end PEqualNP.Outside.L_meta_144989

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_144989 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724876265097352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144989.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_144989.witness]
  · decide +kernel
