import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156940_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_156940_aux

open PEqualNP.Outside.L_meta_156940_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156940 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178120478195712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
