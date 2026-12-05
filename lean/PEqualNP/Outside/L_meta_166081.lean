import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166081_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166081_aux

open PEqualNP.Outside.L_meta_166081_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1013043898937707023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
