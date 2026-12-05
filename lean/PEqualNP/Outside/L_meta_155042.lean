import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155042

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_155042

theorem PEqualNP.Outside.L_meta_155042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254002554437632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155042.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155042.witness]
