import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154612

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_154612

theorem PEqualNP.Outside.L_meta_154612 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336698820427690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_154612.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_154612.witness]
