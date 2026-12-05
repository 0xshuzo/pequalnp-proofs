import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171133

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_171133

theorem PEqualNP.Outside.L_meta_171133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658037967847423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_171133.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171133.witness]
