import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166142_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩
end PEqualNP.Outside.L_meta_166142_aux

open PEqualNP.Outside.L_meta_166142_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623545081290912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
