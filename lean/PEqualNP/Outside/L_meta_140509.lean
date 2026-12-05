import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140509_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140509_aux

open PEqualNP.Outside.L_meta_140509_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_140509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123139656810495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
