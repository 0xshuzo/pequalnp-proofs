import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153796_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_153796_aux

open PEqualNP.Outside.L_meta_153796_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069700849936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
