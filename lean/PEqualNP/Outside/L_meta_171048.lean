import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171048_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_171048_aux

open PEqualNP.Outside.L_meta_171048_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_171048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468095273609527295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
