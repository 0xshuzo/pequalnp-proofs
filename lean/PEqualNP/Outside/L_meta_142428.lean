import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142428_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142428_aux

open PEqualNP.Outside.L_meta_142428_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563670553788330 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
