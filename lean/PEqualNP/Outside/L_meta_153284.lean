import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153284

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 1]⟩], 13⟩

end PEqualNP.Outside.L_meta_153284

theorem PEqualNP.Outside.L_meta_153284 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757958290525572319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153284.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153284.witness]
