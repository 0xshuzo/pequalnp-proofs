import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155623

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155623

theorem PEqualNP.Outside.L_meta_155623 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043205308429107 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155623.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155623.witness]
