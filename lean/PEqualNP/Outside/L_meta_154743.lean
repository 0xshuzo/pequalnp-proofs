import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154743_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_154743_aux

open PEqualNP.Outside.L_meta_154743_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_154743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281471540736819 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
