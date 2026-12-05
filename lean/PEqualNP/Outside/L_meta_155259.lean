import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155259

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155259

theorem PEqualNP.Outside.L_meta_155259 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082287782410714880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155259.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155259.witness]
