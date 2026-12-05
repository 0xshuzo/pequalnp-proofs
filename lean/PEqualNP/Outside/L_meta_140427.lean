import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140427_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140427_aux

open PEqualNP.Outside.L_meta_140427_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377781652142882730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
