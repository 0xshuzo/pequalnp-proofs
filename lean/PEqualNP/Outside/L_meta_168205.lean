import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168205

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_168205

theorem PEqualNP.Outside.L_meta_168205 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313183832768512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_168205.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168205.witness]
