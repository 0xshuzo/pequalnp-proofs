import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143250_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_143250_aux

open PEqualNP.Outside.L_meta_143250_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (251662095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
