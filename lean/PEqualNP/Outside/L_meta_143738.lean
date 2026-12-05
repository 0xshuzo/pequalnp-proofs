import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143738_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_143738_aux

open PEqualNP.Outside.L_meta_143738_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (74766790706176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
