import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166728_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166728_aux

open PEqualNP.Outside.L_meta_166728_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_166728 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709536452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
