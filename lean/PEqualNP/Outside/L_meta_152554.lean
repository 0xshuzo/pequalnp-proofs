import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152554_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [5, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_152554_aux

open PEqualNP.Outside.L_meta_152554_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_152554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216890487831527424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
