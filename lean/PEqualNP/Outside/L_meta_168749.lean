import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168749

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [10, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_168749

theorem PEqualNP.Outside.L_meta_168749 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085086101244174175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_168749.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168749.witness]
