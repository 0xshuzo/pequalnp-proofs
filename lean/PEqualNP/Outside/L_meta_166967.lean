import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166967

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [4, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_166967

theorem PEqualNP.Outside.L_meta_166967 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17364456229558681600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_166967.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166967.witness]
