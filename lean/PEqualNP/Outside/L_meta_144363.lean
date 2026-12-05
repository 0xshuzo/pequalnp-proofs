import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144363_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 6]⟩], 8⟩
end PEqualNP.Outside.L_meta_144363_aux

open PEqualNP.Outside.L_meta_144363_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226345803113352192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
