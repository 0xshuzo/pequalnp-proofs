import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156948_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_156948_aux

open PEqualNP.Outside.L_meta_156948_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_156948 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289356276260667392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
