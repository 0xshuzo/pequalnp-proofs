import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153255

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_153255

theorem PEqualNP.Outside.L_meta_153255 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3459028400637800448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_153255.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153255.witness]
