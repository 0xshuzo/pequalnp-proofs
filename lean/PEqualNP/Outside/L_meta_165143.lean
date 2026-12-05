import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165143_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_165143_aux

open PEqualNP.Outside.L_meta_165143_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_165143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6151729483869081680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
