import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156823

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156823

theorem PEqualNP.Outside.L_meta_156823 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630685420289792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156823.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156823.witness]
