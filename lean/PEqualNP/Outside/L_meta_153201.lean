import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153201_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_153201_aux

open PEqualNP.Outside.L_meta_153201_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153201 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293468101219601 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
