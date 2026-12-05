import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168535

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168535

theorem PEqualNP.Outside.L_meta_168535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14356542370558771 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168535.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168535.witness]
