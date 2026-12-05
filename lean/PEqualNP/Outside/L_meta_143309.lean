import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143309_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143309_aux

open PEqualNP.Outside.L_meta_143309_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143309 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889326430589865164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
