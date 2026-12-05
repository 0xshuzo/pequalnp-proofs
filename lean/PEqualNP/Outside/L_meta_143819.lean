import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143819_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_143819_aux

open PEqualNP.Outside.L_meta_143819_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446533246649843776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
