import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168000

theorem PEqualNP.Outside.L_meta_168000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (104999065509759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168000.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168000.witness]
