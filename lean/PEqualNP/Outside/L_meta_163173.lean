import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163173

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_163173

theorem PEqualNP.Outside.L_meta_163173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445320140867813568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_163173.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_163173.witness]
