import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170646

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_170646

theorem PEqualNP.Outside.L_meta_170646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058058515972096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_170646.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170646.witness]
