import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165279_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_165279_aux

open PEqualNP.Outside.L_meta_165279_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_165279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578429096461017120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
