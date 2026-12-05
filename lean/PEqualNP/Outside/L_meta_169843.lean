import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169843

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_169843

theorem PEqualNP.Outside.L_meta_169843 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084943866757161120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_169843.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169843.witness]
