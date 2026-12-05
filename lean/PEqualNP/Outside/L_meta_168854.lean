import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168854_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_168854_aux

open PEqualNP.Outside.L_meta_168854_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_168854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658037428863168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
