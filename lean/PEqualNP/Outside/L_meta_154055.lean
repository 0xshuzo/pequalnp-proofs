import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154055

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_154055

theorem PEqualNP.Outside.L_meta_154055 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718929183234719744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_154055.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154055.witness]
