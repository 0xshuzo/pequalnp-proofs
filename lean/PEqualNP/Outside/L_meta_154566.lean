import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154566_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩], 12⟩
end PEqualNP.Outside.L_meta_154566_aux

open PEqualNP.Outside.L_meta_154566_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154566 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630837198848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
