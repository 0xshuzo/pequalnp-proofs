import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169636_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_169636_aux

open PEqualNP.Outside.L_meta_169636_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073591913724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
