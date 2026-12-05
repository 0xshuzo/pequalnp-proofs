import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145427_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩], 9⟩
end PEqualNP.Outside.L_meta_145427_aux

open PEqualNP.Outside.L_meta_145427_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17307386354731069488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
