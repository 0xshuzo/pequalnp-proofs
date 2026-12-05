import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156172

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_156172

theorem PEqualNP.Outside.L_meta_156172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229783230309536085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_156172.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156172.witness]
