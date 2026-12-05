import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145455_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_145455_aux

open PEqualNP.Outside.L_meta_145455_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294936712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
