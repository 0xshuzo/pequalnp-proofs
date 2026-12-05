import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150420

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_150420

theorem PEqualNP.Outside.L_meta_150420 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148633211959268608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_150420.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150420.witness]
