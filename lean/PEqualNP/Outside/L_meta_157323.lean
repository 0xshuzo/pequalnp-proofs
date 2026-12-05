import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157323

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157323

theorem PEqualNP.Outside.L_meta_157323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_157323.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157323.witness]
