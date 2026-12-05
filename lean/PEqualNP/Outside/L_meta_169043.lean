import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169043_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_169043_aux

open PEqualNP.Outside.L_meta_169043_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_169043 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17714158537187262463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
