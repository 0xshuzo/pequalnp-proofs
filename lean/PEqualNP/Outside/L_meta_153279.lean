import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153279_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_153279_aux

open PEqualNP.Outside.L_meta_153279_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_153279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152833539650072575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
