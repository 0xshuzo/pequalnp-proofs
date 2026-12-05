import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140700_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140700_aux

open PEqualNP.Outside.L_meta_140700_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140700 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239696833204175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
