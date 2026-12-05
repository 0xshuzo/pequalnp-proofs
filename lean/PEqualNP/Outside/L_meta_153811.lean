import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153811

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_153811

theorem PEqualNP.Outside.L_meta_153811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446591748399396213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_153811.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153811.witness]
