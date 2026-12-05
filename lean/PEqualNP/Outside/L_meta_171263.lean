import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171263

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_171263

theorem PEqualNP.Outside.L_meta_171263 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757320200119176328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_171263.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_171263.witness]
