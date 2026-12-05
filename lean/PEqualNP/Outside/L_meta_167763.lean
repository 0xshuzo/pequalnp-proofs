import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167763

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_167763

theorem PEqualNP.Outside.L_meta_167763 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12970262063925403808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_167763.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167763.witness]
