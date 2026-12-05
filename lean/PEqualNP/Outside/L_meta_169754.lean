import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169754_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_169754_aux

open PEqualNP.Outside.L_meta_169754_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169754 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327647950484154922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
