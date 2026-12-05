import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144775_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144775_aux

open PEqualNP.Outside.L_meta_144775_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_144775 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37532287543978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
