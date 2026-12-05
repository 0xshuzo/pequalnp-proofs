import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152317

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_152317

theorem PEqualNP.Outside.L_meta_152317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148950013047567733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_152317.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152317.witness]
