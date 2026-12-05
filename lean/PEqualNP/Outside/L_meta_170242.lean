import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170242_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_170242_aux

open PEqualNP.Outside.L_meta_170242_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170242 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (143833713401069568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
