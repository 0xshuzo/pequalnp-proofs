import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157278

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_157278

theorem PEqualNP.Outside.L_meta_157278 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297660500064010239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157278.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157278.witness]
