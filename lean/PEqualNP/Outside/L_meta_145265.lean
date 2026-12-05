import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145265_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145265_aux

open PEqualNP.Outside.L_meta_145265_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145265 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530243968536335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
