import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166592_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 9]⟩], 12⟩
end PEqualNP.Outside.L_meta_166592_aux

open PEqualNP.Outside.L_meta_166592_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166592 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149969064794320384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
