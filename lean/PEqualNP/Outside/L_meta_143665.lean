import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143665_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143665_aux

open PEqualNP.Outside.L_meta_143665_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143665 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592571148810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
