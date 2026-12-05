import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_152000

theorem PEqualNP.Outside.L_meta_152000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095216660718 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_152000.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152000.witness]
