import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142417_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_142417_aux

open PEqualNP.Outside.L_meta_142417_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_142417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048732847112192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
