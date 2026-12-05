import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167282_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_167282_aux

open PEqualNP.Outside.L_meta_167282_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4340357387568024588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
