import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145988_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 3]⟩], 9⟩
end PEqualNP.Outside.L_meta_145988_aux

open PEqualNP.Outside.L_meta_145988_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_145988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374779942438174720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
