import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142256_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_142256_aux

open PEqualNP.Outside.L_meta_142256_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142256 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217713851596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
