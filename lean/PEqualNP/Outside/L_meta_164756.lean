import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164756

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_164756

theorem PEqualNP.Outside.L_meta_164756 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440832729831440384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_164756.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164756.witness]
