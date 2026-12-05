import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169171

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_169171

theorem PEqualNP.Outside.L_meta_169171 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178727962786199029 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_169171.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169171.witness]
