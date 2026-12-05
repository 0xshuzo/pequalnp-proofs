import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166750_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩
end PEqualNP.Outside.L_meta_166750_aux

open PEqualNP.Outside.L_meta_166750_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588498421829840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
