import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146074_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩], 9⟩
end PEqualNP.Outside.L_meta_146074_aux

open PEqualNP.Outside.L_meta_146074_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_146074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879237384896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
