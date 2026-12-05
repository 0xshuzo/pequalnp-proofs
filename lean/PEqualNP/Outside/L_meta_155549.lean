import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155549

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155549

theorem PEqualNP.Outside.L_meta_155549 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222124651446272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_155549.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155549.witness]
