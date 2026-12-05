import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170913_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_170913_aux

open PEqualNP.Outside.L_meta_170913_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8629028554568398784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
