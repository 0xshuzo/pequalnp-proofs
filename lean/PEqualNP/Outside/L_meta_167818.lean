import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167818_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167818_aux

open PEqualNP.Outside.L_meta_167818_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_167818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554264243770490675 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
