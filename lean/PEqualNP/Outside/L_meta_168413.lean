import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168413

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168413

theorem PEqualNP.Outside.L_meta_168413 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859298043912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168413.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168413.witness]
