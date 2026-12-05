import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152503

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152503

theorem PEqualNP.Outside.L_meta_152503 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089606260921143103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_152503.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152503.witness]
