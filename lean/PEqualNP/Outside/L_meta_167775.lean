import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167775

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_167775

theorem PEqualNP.Outside.L_meta_167775 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361711902172120325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167775.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167775.witness]
