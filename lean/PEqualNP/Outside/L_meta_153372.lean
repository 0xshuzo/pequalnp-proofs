import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153372

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_153372

theorem PEqualNP.Outside.L_meta_153372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48132216722554880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153372.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153372.witness]
