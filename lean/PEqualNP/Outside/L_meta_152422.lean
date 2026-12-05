import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152422

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_152422

theorem PEqualNP.Outside.L_meta_152422 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950365884841984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_152422.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152422.witness]
