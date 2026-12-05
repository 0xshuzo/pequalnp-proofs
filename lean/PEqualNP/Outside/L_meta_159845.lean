import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159845

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_159845

theorem PEqualNP.Outside.L_meta_159845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17077649786670153727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_159845.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_159845.witness]
